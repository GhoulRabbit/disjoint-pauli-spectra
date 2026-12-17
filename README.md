# Disjoint Pauli spectra with vanishing peaks

Zirun Nie · Qiuzhen College, Tsinghua University · 17 December 2026 · Version 1.0

[PDF](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/disjoint-pauli-spectra/) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/disjoint-pauli-spectra/tree/v1.0) · [Lean verification](lean/README.md)

## Can two disjoint Pauli spectra both avoid a peak of modulus one?

**Yes.** For a unit vector u, consider the largest squared ordinary expectation |u* P u|² over nonidentity Paulis and the largest squared transpose amplitude |uᵀ P u|² over all Paulis, including the identity. Let Λ be the largest of the four peaks for a pair u,v. The overlap C sums the products of their squared ordinary expectations off the identity.

[Zhaoting Ye, Conjecture 1, p. 34, equation (6.4)](https://github.com/LingyeNBird/asymptotic-multiqubit-magic/blob/67ba604a38a0d52b3bfa2cc7adcfa16279914311/paper/main.pdf) asks whether C ≥ κ(1 − Λ)² holds with a positive universal κ. Our 12-qubit example has C = 0 and Λ = 1/16, disproving the proposed unified Λ-disjointness trade-off. This is an intermediate conjecture in the study of [Open Quantum Problem E28](https://openquantumproblems.com/p/E28) on maximal stabilizer Rényi entropy. Section 6 explains the large fourth moments of these examples.

* Three states with pairwise C = 0 exist on every m ≥ 12 qubits, with squared peaks O(2^(−m/2)).
* When support sizes multiply to 2^m, disjointness is equivalent to a binary tiling with constant moduli, and counterexamples exist exactly for m ≥ 10.
* For q a power of four, n ≥ 3 odd and N = q^n, there are q − 1 states supported on N positions in dimension N², with peak q/N. The sparse packing bound is q.
* For n = 3, if the average overlap E with the specified finite set of phase variants is at most 1/64, squared distance to a flat vector on a maximal totally singular affine subspace is at most E. The constant one is optimal.

## 泡利谱在单位元外互不相交时，普通峰值和转置峰值能否同时趋于零？

可以。12 个量子比特的反例直接推翻了 Ye 的统一峰值与不交性猜想。两张图的点两两相加，恰好覆盖整个空间一次。这个性质让我们可以自由选择相位，再利用二次型的秩同时控制转置后的峰值。论文也给出了几乎不交时的稳定性定理。

## Reproducing the calculations

Use Python 3.10 or later with assertions enabled. All three checks use the standard library.

```sh
python -B check_instance.py
python -B certificates.py
python -B check_extension.py
```

[Expected output](checks.txt) covers all three slopes in 12 qubits, the packed tables, the additional rows for 12–19 qubits, and the cubic shift test. [Lean instructions and scope](lean/README.md) describe the 40 theorems. Lean establishes the strict inequality Λ < 1 and C = 0 for one concrete pair. The exact peak and the infinite families are proved in the paper.

For the PDF use XeLaTeX with Times New Roman and TeX Gyre Termes Math, and run three times in an empty directory to stabilize the page labels.

## Citation

```bibtex
@techreport{Nie2026Disjoint,
  author = {Nie, Zirun},
  title = {Disjoint {Pauli} spectra with vanishing peaks},
  institution = {Qiuzhen College, Tsinghua University},
  year = {2026},
  note = {Version 1.0, 17 December 2026},
  url = {https://github.com/GhoulRabbit/disjoint-pauli-spectra/tree/v1.0}
}
```

Astra, an OpenAI AI assistant, identified the problem, found the constructions and proofs, compared them with the literature, wrote the manuscript, and implemented and ran the arithmetic and Lean checks.
