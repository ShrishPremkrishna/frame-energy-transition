# The first transition of the p-frame energy

Shrish Premkrishna · December 22, 2026, credits revised December 23, 2026

[Paper (PDF, 7 pages)](paper/transition.pdf) · [LaTeX source](paper/transition.tex) · [Lean proof](lean/README.md)

Let d < N < 2d. How should one place N unit vectors in d dimensions so that the sum of |⟨xᵢ, xⱼ⟩|^p over all i ≠ j is as small as possible?

One candidate is an orthonormal basis with N − d of its vectors taken twice. The sum is then 2(N − d). For larger p it is better to replace three of the vectors by an equilateral triangle in a plane, which contributes 6/2^p instead of 2. The two are equal for p = log 3 / log 2 = 1.5849….

**Theorem.** The repeated basis is optimal if and only if p ≤ log 3 / log 2, for all d and N with d < N < 2d, for real and for complex vectors.
For p < log 3 / log 2 there are no other minimizers, up to factors of absolute value one. For p = log 3 / log 2 the minimizers are the orthogonal unions of single vectors, pairs of equal vectors and equilateral triangles, with N − d pairs and triangles in total.

**The tool.** Let Q be an orthogonal projection of rank r, and let q ≥ log 3 / log(3/2) = 2.7095…. Then the sum of |Qᵢⱼ|^q over all i ≠ j is at most 2^(1−q) r. This is sharp for r ≤ N/2, where N is the size of Q, and the range of q is the best possible.

**These theorems are not new.** They were first posted by Lluis Eriksson on December 20, 2026 ([Repeated bases and the first transition in frame energy](https://airr.science/papers/ARR-2026-7QCCAGWWGY8PFT5E/versions/v1/)): the exponent log 3 / log 2 with all minimizers, for all d < N < 2d, for real and for complex vectors, also for matrices, and the inequality for projections with its cases of equality. That paper gives the sharp constant in the inequality for every q > 2, where we have only q ≥ log 3 / log(3/2), and the method is similar. We found it only after this paper was public. What this repository adds is a formal proof in Lean.

**What was known before.** Park ([arXiv:1902.09443](https://arxiv.org/abs/1902.09443)), and then Glazyrin and Park ([arXiv:1901.06096](https://arxiv.org/abs/1901.06096)), conjectured for all N that evenly repeated bases are optimal exactly up to an exponent that depends only on the integer part k of N/d. They proved optimality for k = 1 and p ≤ 2 log((2m + 1)/(2m)) / log((m + 1)/m), where m = N − d.
Xu and Xu ([arXiv:1907.10861](https://arxiv.org/abs/1907.10861)) settled N = d + 1 completely. Their proof contains the inequality above for projections of rank one. The way back to the vectors is due to Glazyrin ([arXiv:1904.11159](https://arxiv.org/abs/1904.11159), Section 5), after Bukh and Cox. The inequality for projections of higher rank, and with it all N ≥ d + 2, is due to Eriksson.
For three vectors in the plane, Ehler and Okoudjou ([arXiv:1101.0140](https://arxiv.org/abs/1101.0140)) found the exponent log 3 / log 2 and both minimizers. They also proved that for N = kd evenly repeated bases are optimal for all p < 2, which is why N = 2d is excluded above. In the plane, Ben-Av, Chen, Goldberger, Kang and Okoudjou ([2024](https://par.nsf.gov/servlets/purl/10599362)) proved optimality for all odd N and p ≤ log 3 / log 2. The paper gives the full account.

**What is open.** The theorem is the case k = 1 of the conjecture. For k ≥ 2 the exact exponent is not known. Evenly repeated bases are optimal for p ≤ 2k/(k + 1), by a theorem of Adrián Vázquez Velasco ([note of December 12, 2026](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/a0afc4cb6/results/analysis-probability-and-optimization/r045-balanced-repetitions-and-frame-energies/PROOF.md)), which also bounds the exponent from above. Eriksson proved that it is 2 − 1/(2k log 2) + O(k^(−5/4)). The [first paper](https://github.com/ShrishPremkrishna/frame-energy-orthonormal-bases) of this series has a Lean proof for the range p ≤ 2k/(k + 1).

**What is formal.** Lean proves the theorem with all cases of equality, for real and for complex vectors, the bound for matrices, and the inequality for projections at the critical exponent q = log 3 / log(3/2), also with all cases of equality. The statements are in [Statement.lean](lean/FrameTransition/Statement.lean) and [ProjectionStatement.lean](lean/FrameTransition/ProjectionStatement.lean), without proofs.

| Result in the paper | Lean theorem |
|---|---|
| Theorem 1.1 | `sharpVectorTheorem` |
| Theorem 1.1 (i) and (ii), real vectors, written out | `sharpRealTheorem` |
| Theorem 1.2 for q = log 3 / log(3/2) | `projectionTheorem` |
| Theorem 4.1, matrices | `sharpMatrixTheorem` |

The case q > log 3 / log(3/2) of Theorem 1.2 follows from the critical case in a few lines and is not formal. More on the proof and how to check it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE).
