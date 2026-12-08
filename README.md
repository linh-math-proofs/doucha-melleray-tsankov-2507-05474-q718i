# A Non-Trivial Minimal Subshift of Finite Type on a Non-Finitely Generated Group

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

In Dense and comeager conjugacy classes in zero-dimensional dynamics (arXiv:\allowbreak 2507.05474, Section 7.3), Doucha, Melleray, and Tsankov asked in Question 7.18(i) (restated as Question 1 in Salo, arXiv:\allowbreak 2507.06599) whether there exists a countable non-finitely generated group admitting a non-trivial minimal subshift of finite type. We answer this question affirmatively by constructing a non-trivial minimal binary subshift of finite type on a countable non-finitely generated semidirect product $G = K \rtimes_\sigma D$.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
