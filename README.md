# The MMSE conjecture holds for bounded inputs

**Jose Antonio Lara Benitez**

[Article (PDF)](paper/mmse-bounded.pdf) · [LaTeX sources](paper/) · [Main theorem in Lean](lean/Two/Final.lean) · [Verification](verification/README.md)

Let $Z$ be standard Gaussian noise that is independent of a real input $X$. The minimum mean-square error at the signal-to-noise ratio $s$ is

$$M_X(s)=\mathbb E[(X-\mathbb E[X\mid \sqrt{s}X+Z])^2].$$

Guo, Wu, Shamai and Verdú conjectured in 2011 that the function $M_X$ determines the law of $X$ up to translation and reflection. This is false in general ([counterexample](https://arxiv.org/abs/2612.27963)). This repository contains a proof that it is true for all bounded inputs, and a complete formal proof in Lean 4.

**Theorem.** Let $X$ and $Y$ be bounded real random variables. The following are equivalent.

1. The laws of $X$ and $Y$ agree up to a translation and a reflection.
2. $M_X(s)=M_Y(s)$ for every $s\ge 0$.
3. $M_X(s)=M_Y(s)$ for every $s$ in some infinite bounded set of positive numbers.
4. There is a sequence $s_k>0$ tending to zero with $M_X(s_k)-M_Y(s_k)=o(s_k^n)$ for every $n$.

If the laws do not agree up to a translation and a reflection, then $|M_X(s)-M_Y(s)|\ge s^n$ for some $n$ and all small $s>0$. The equivalence of 2, 3 and 4 was known ([Theorem 1.4](https://arxiv.org/abs/2612.27963)). The new statement is that they imply 1.

**Current release: [manuscript-2026-12-25](https://github.com/JALB-epsilon/mmse-bounded/tree/manuscript-2026-12-25).** It contains the article and the Lean files that the article cites. The file names in the table of Section 11 are links to the declarations in this release.

## Related papers of the author

- [A counterexample to the MMSE conjecture](https://arxiv.org/abs/2612.27963) shows that the conjecture is false without the assumption that the inputs are bounded.
- [First absolute moments of partial sums do not characterize the Gaussian law](https://arxiv.org/abs/2612.20988) introduced the method behind that counterexample, for a question of Braverman, Mallows and Shepp.

## The formal statement

The theorem is [`MMSE.bounded_inputs`](lean/Two/Final.lean). Its statement uses only definitions of Mathlib: random variables on two probability spaces that are bounded almost surely, independent noise with the law `gaussianReal 0 1`, and the conditional expectation of Mathlib. The lower bound is [`MMSE.bounded_separate`](lean/Two/Final.lean).

Four further theorems test the statement.

| Declaration | Meaning |
|---|---|
| [`MMSE.exists_input`](lean/Two/Final.lean) | every law with compact support is the law of an input that satisfies the hypotheses |
| [`MMSE.error_zero`](lean/Two/Final.lean) | at $s=0$ the error is the variance |
| [`MMSE.Article.least_error`](lean/Two/Sanity.lean) | no square-integrable estimator that uses only the observation has a smaller error |
| [`MMSE.Article.error_attained`](lean/Two/Sanity.lean) | there is such an estimator with exactly this error |

The assumption that the inputs are bounded cannot be dropped. [`WithoutBound.lean`](verification/WithoutBound.lean) proves that the same formal statement with a finite second moment in place of boundedness is false. It uses the formal [counterexample](https://github.com/JALB-epsilon/mmse-conjecture-counterexample).

Section 11 of the article lists the formal version of every numbered statement. The remarks between the numbered statements are not part of the formal proof.

## The files

| Folder | Content |
|---|---|
| [`lean/Contour`](lean/Contour) | the Gaussian channel, contour integrals, equations between the zeros |
| [`lean/Motion`](lean/Motion) | the running maximum and the cancellation of pair forces |
| [`lean/Bounded`](lean/Bounded) | the balance point, the motion of one zero, every zero has an index |
| [`lean/Match`](lean/Match) | the indices of two laws with the same error function |
| [`lean/Two`](lean/Two) | two laws with common indices are equal, the main theorem |

## Build

The project uses Lean 4.29.0-rc3 and a fixed version of Mathlib.

```
lake exe cache get
lake build
```

[`lean/Audit.lean`](lean/Audit.lean) collects the axioms behind every declaration that the article cites. They are `propext`, `Classical.choice` and `Quot.sound`, and the file does not compile if there is another one.

The kernel of Lean and three further checkers, Nanoda, con-ron and con-leche, accepted the proof. See the [verification record](verification/README.md).

## License

The Lean files are distributed under the [Apache License 2.0](LICENSE). The article and its sources are not covered by this license.
