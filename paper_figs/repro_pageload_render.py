"""When the browser renders the last resource the proxy delivered (tab:pageload).

Used by repro_pageload_measure.py.  Measured from inside the page:

- RENDER_INIT_JS runs before any page script.  It records the time of every
  animation frame (requestAnimationFrame), element load events
  (img/script/link/iframe, with img.decode() for images), font loadingdone
  events and the last DOM mutation.
- After the batch, RENDER_READ_JS returns those along with Resource Timing,
  navigation timing, first-contentful-paint and image positions.
- last_render() decides, for each resource the proxy delivered, when the
  browser was done with it (processed), and when that was rendered: the
  first frame that starts at or after processed.
    * page HTML: processed when parsing ends (domInteractive; DOMContentLoaded
      would also wait for deferred scripts); rendered no earlier than FCP.
    * other resources: processed at max(responseEnd, the element's
      load/decode event).  Fonts also wait for the next font loadingdone event.
- The result is the latest of these render times.  A second variant leaves
  out images that end up outside the first viewport.
- Requests the page did not make itself are excluded and listed, because
  they never render in the page: the favicon (no Resource Timing entry) and
  the icons and manifest a page declares with <link rel=...icon/manifest>
  (e.g. apple-touch-icon), which Firefox fetches but doesn't draw.

Times are ms from navigation start (performance.timeOrigin), like FCP.
"""

RENDER_INIT_JS = r"""(() => {
  if (window !== window.top || window.__lwr) return;
  const now = () => performance.now();
  const R = window.__lwr = {frames: [], loads: {}, fonts: [], last_mutation: null};
  const tick = t => { R.frames.push(t); requestAnimationFrame(tick); };
  requestAnimationFrame(tick);
  const note = (u, t) => { if (u) (R.loads[u] = R.loads[u] || []).push(t); };
  window.addEventListener('load', e => {
    const el = e.target;
    if (!el || el === window || el === document || !el.tagName) return;
    const u = el.currentSrc || el.src || el.href || el.data;
    const t = now();
    note(u, t);
    if (el.tagName === 'IMG' && el.decode)
      el.decode().then(() => note(u, now()), () => {});
  }, true);
  document.fonts && document.fonts.addEventListener('loadingdone', () => R.fonts.push(now()));
  new MutationObserver(() => { R.last_mutation = now(); })
    .observe(document, {subtree: true, childList: true, attributes: true, characterData: true});
})()"""

RENDER_READ_JS = r"""() => {
  const R = window.__lwr || {frames: [], loads: {}, fonts: [], last_mutation: null};
  const n = performance.getEntriesByType('navigation')[0] || {};
  const p = performance.getEntriesByName('first-contentful-paint')[0];
  const vw = innerWidth, vh = innerHeight;
  const seen = el => {
    const r = el.getBoundingClientRect();
    return r.width > 0 && r.height > 0 && r.bottom > 0 && r.right > 0 && r.top < vh && r.left < vw;
  };
  const imgs = [...document.images].map(i => ({url: i.currentSrc || i.src, in_viewport: seen(i)}));
  // CSS background images, by the element that shows them.
  for (const el of document.querySelectorAll('*')) {
    const b = getComputedStyle(el).backgroundImage;
    if (!b || b === 'none') continue;
    for (const m of b.matchAll(/url\("?(.*?)"?\)/g)) {
      try { imgs.push({url: new URL(m[1], document.baseURI).href, in_viewport: seen(el)}); } catch (e) {}
    }
  }
  return {frames: R.frames, loads: R.loads, fonts: R.fonts, last_mutation: R.last_mutation,
          fcp: p ? p.startTime : null,
          dcl: n.domContentLoadedEventEnd || null, load: n.loadEventEnd || null,
          dom_interactive: n.domInteractive || null,
          doc_url: location.href,
          resources: performance.getEntriesByType('resource').map(e => (
            {url: e.name, type: e.initiatorType, response_end: e.responseEnd})),
          images: imgs, scroll_y: scrollY,
          icons: [...document.querySelectorAll('link[rel~="icon" i], link[rel*="-icon" i], '
                                              + 'link[rel="mask-icon" i], link[rel="manifest" i]')]
                 .map(l => l.href)};
}"""

FONT_EXT = (".woff2", ".woff", ".ttf", ".otf", ".eot")


def _strip(u):
    return u.split("://", 1)[-1].split("#", 1)[0]


def _first_frame_at(frames, t):
    """Start time of the first frame at or after t (None if no frame came after)."""
    for f in frames:
        if f >= t:
            return f
    return None


def last_render(data, delivered_urls):
    """delivered_urls: URLs the proxy answered with content (for the private
    system, only those lightweb has).  Returns a dict of results (times in ms)."""
    frames = sorted(data.get("frames") or [])
    by_url = {}
    for e in data.get("resources") or []:
        by_url.setdefault(_strip(e["url"]), []).append(e)
    loads = {}
    for u, ts in (data.get("loads") or {}).items():
        loads.setdefault(_strip(u), []).extend(ts)
    fonts = sorted(data.get("fonts") or [])
    in_view = {}
    for im in data.get("images") or []:
        k = _strip(im["url"])
        in_view[k] = in_view.get(k, False) or im["in_viewport"]
    doc = _strip(data.get("doc_url") or "")
    icons = {_strip(u) for u in data.get("icons") or []}

    items, not_in_page = [], []
    for url in dict.fromkeys(delivered_urls):  # keep order, drop repeats
        k = _strip(url)
        if k == doc or k.rstrip("/") == doc.rstrip("/"):
            # Parsing done (domInteractive), not DOMContentLoaded: DCL also
            # waits for deferred scripts, which for webmd aren't in lightweb
            # and only get an empty reply when the batch ends.
            done = data.get("dom_interactive") or data.get("dcl")
            if done is None:
                continue
            f = _first_frame_at(frames, done)
            r = max(x for x in (f, data.get("fcp")) if x is not None) if (f or data.get("fcp")) else None
            items.append({"url": url, "kind": "document", "processed": done, "rendered": r,
                          "in_viewport": True})
            continue
        entries = by_url.get(k)
        if not entries or k in icons:
            not_in_page.append(url)
            continue
        processed = max(e["response_end"] for e in entries)
        if k in loads:
            processed = max(processed, max(loads[k]))
        kind = entries[0]["type"]
        if k.lower().endswith(FONT_EXT):
            kind = "font"
            later = [t for t in fonts if t >= processed]
            if later:
                processed = later[0]
        # in_viewport: True/False for images placed by <img> or a CSS
        # background; None (kept in the viewport variant) for everything else.
        items.append({"url": url, "kind": kind, "processed": processed,
                      "rendered": _first_frame_at(frames, processed),
                      "in_viewport": in_view.get(k, False if kind == "img" else None)})

    def latest(xs):
        xs = [x for x in xs if x["rendered"] is not None]
        return max(xs, key=lambda x: x["rendered"]) if xs else None

    last = latest(items)
    last_vp = latest([x for x in items if x["in_viewport"] is not False])
    gaps = [b - a for a, b in zip(frames, frames[1:])]
    return {
        "last_render_ms": last and last["rendered"],
        "last_render_url": last and last["url"],
        "last_render_viewport_ms": last_vp and last_vp["rendered"],
        "last_render_viewport_url": last_vp and last_vp["url"],
        "render_items": [[x["url"], x["kind"], _r(x["processed"]), _r(x["rendered"]), x["in_viewport"]]
                         for x in items],
        "render_unrendered": [x["url"] for x in items if x["rendered"] is None],
        "render_not_page_resources": not_in_page,
        "last_dom_mutation_ms": data.get("last_mutation"),
        "frames": len(frames),
        "frame_gap_median_ms": _r(sorted(gaps)[len(gaps) // 2]) if gaps else None,
        "frame_gap_max_ms": _r(max(gaps)) if gaps else None,
        "frames_end_ms": _r(frames[-1]) if frames else None,
    }


def _r(x):
    return None if x is None else round(x, 1)
