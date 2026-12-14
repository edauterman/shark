#import numpy

class Counters:
    def __init__(self):
        self.counters = {
            'total': 0,
            'good': 0,
            'meaningless': 0,
            'foreign': 0,
            'badwords': 0,
            'no_url': 0,
        }

        self.doclens = []

    def add_doclen(self, doclen):
        self.doclens.append(doclen)

    def bump(self, name):
        self.counters[name] += 1

    def val(self, name):
        return self.counters[name]

    def print(self, f):
        keys = sorted(self.counters.keys())
        f.write("\n\n")
        for k in keys:
            f.write("%12s: % 7d\n" % (k, self.val(k)))
        f.write("\n")
        f.write("Doc length stats:\n")
        f.write("\t Min: % 7d\n" % min(self.doclens))
        f.write("\t Max: % 7d\n" % max(self.doclens))
        #f.write("\tMed: % 5d\n" % numpy.median(self.doclens))
        #f.write("\tStd: % 5d\n" % numpy.std(self.doclens))
        #f.write("\tAvg: % 5d\n" % numpy.average(self.doclens))
        f.write("\t Avg: % 7d\n" % (sum(self.doclens) / self.val('good')))