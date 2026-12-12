# Fuglede’s conjecture on cyclic groups of orders pⁿm and pⁿqᵃm

Ali Uyar · [Paper and archive](https://doi.org/10.5281/zenodo.25109611) · [Project page](https://aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/)

A nonempty set is **spectral** if some characters restricted to it form an orthogonal basis. It **tiles** if translates cover every group element exactly once. The finite cyclic Fuglede conjecture asks whether these properties coincide.

## What the proof covers

- **A.** For a prime p, n ≥ 1 and square-free m coprime to p, the equivalence holds in ℤ/(pⁿm). Every spectral size divides the group order.
- **B.** In ℤ/(pⁿst), fix size pᵛs with p prime, 0 ≤ v ≤ n, positive s and t, gcd(s,t) = gcd(p,st) = 1 and the largest power of two dividing t less than p. The equivalence holds. Reduction modulo pⁿs is injective on each member of a spectral pair, and the images still form a spectral pair.
- **C.** For distinct primes p and q, positive n and a, and square-free m coprime to pq, every tile in ℤ/(pⁿqᵃm) is spectral. The converse holds here for odd p with p > gcd(2,m) q^(a−1) for odd q or p > 2ᵃ for q = 2.

In each equivalence, all sets sharing a spectrum can use the same translations for the given factorization. The proof reads the required zero digits from character sums over that spectrum. The general converse in C, arbitrary orders with three repeated primes and the real line are outside this proof.

Theorem A extends the square-free equivalence of [Tan and Zhang](https://arxiv.org/abs/2610.02218). See also [Somlai](https://arxiv.org/abs/2607.26534) on square-free orders and [Song and Wang](https://arxiv.org/abs/2611.38476) for the full two-prime result when m = 1.

## Read and check

[Challenge.lean](Challenge.lean) contains the definitions and nine statements using Mathlib alone. Each statement ends in a deliberate Comparator placeholder. Only this statement section turns off the associated Lean warning. [Solution.lean](Solution.lean) imports the [proof development](FugledeCyclic) independently. Import one entry point at a time because they declare the same names.

[comparator.json](comparator.json) lists all nine results in the namespace `FugledeCyclic.Results`. There are no unspecified definitions. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

With Elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution FugledeCyclic.TheoremsAB FugledeCyclic.Size \
  FugledeCyclic.Projection FugledeCyclic.ForwardC FugledeCyclic.TheoremC
```

To print all nine axiom lists with jq installed, run

```sh
{ echo 'import Solution'
  jq -r '.theorem_names[] | "#print axioms " + .' comparator.json
} | lake env lean --stdin
```

On Linux with Bubblewrap available, `lake comparator` checks the statements and replays the solution in Lean. The [full Palomar workflow](.github/workflows/palomar-preflight.yml) also runs independent kernel verification. A successful mechanical preflight is separate from editorial review and registration.

## Provenance

This repository ports the [archived Lean 4.34.0 proof](https://github.com/aliuyar1234/verified-math-bounds/tree/f985e770dd5af648e6344a0302ead8e1726beefc/190-fuglede-conjecture-r1-zn/lean) to Lean and Mathlib 4.35.0. It uses public Lean modules and includes the complete proof locally. [Palomar’s minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/toolchains.json) at the pinned revision is 4.35.0-rc2.

AI coding agents operated by Ali Uyar assisted with proofs, formalization, finite checks, internal review and manuscript preparation. An agent also prepared this port and its verification workflow. The work awaits independent human peer review. See [formalization.yaml](formalization.yaml) for sources and scope.

Copyright 2026 Ali Uyar. Licensed under [Apache-2.0](LICENSE).
