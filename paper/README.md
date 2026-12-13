# Manuscript and exact computations

## Files

- [binomial-power-sums.pdf](binomial-power-sums.pdf): the revised manuscript.
- [binomial-power-sums.tex](binomial-power-sums.tex): standalone LaTeX source,
  including the bibliography and all three TikZ figures.
- [verify-certificates.py](verify-certificates.py): exact reconstruction and
  verification of the recurrences and certificate factors in Appendix A.

## Compile the manuscript

With a standard TeX Live installation containing AMS-LaTeX, Latin Modern,
TikZ, microtype, and latexmk, run in this directory:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error binomial-power-sums.tex
```

No separate bibliography file or external figure files are required.
The source contains an AI-methodology statement immediately before
the bibliography.

## Reproduce the certificate checks

The script was checked with Python 3 and python-flint 0.9.0:

```sh
python3 -m pip install python-flint==0.9.0
python3 verify-certificates.py
```

Run Python with assertions enabled. The script uses exact rational
polynomials, reconstructs the primitive recurrences, and checks the
complete polynomial certificate identities. For both signs and
exponents 2 through 14 it checks 26 recurrences, 153 certificate
multiplicities, and 894 recurrence-coefficient multiplicities.

These computations verify the stated finite cases. Equality in the
general primitive-degree upper bound remains conjectural.

## Lean verification

The [root README](../README.md) gives the strict Lean build and audit
commands. The [theorem guide](../docs/revised-results.md) distinguishes
the formalized statements from the general results proved in the paper.
The immutable Lean revision is cited in the manuscript and in
[CITATION.md](../CITATION.md).

