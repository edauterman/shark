
document.getElementById('browse-frame').addEventListener('click', function(event) {
if (event.target.tagName === 'A') {
    event.preventDefault();
    const url = event.target.href;
    linkClick(url);
}
});
