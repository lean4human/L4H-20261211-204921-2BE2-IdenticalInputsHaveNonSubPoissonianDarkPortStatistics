# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dark-port photon statistics for identical inputs at a balanced beam splitter

## Original statement

    Can the photon-number statistics in the dark port ever be sub-Poissonian? In moment form, the conjecture is that every such input state \(\rho\) satisfies
    \[
    \mu^2\le F_2,\qquad
    \mu=\sum_{n=0}^{\infty}n p_n,\qquad F_2=\sum_{n=0}^{\infty}n(n-1)p_n.
    \]
    For finite moments this is \(\operatorname{Var}(N_-)\ge\mu\), and for finite moments with \(\mu>0\) it is equivalent to \(g^{(2)}=F_2/\mu^2\ge 1\).

## Source or original work

    Anaelle Hertz, Noah Lupu-Gladstein, Khabat Heshami, and Aaron Z. Goldberg. Equalities and inequalities from entanglement, loss, and beam splitters. arXiv preprint 2501.02047, version one, 2025. Appendix B, PDF page thirteen, the unnumbered conjecture immediately after Equation B Nine. The matching endpoint inequality is Equation B Six.

## Definitions and assumptions

    Let \(\rho\) be any positive trace-class operator of trace one on the single-mode bosonic Fock space \(\ell^2(\mathbb N_0)\). Send the product input \(\rho\otimes\rho\) into a balanced beam splitter. The dark port is the difference mode with annihilation operator \(a_-=(a_1-a_2)/\sqrt{2}\), where \(a_1\) and \(a_2\) are the input annihilation operators. Write \(N_-=a_-^\dagger a_-\). Let \(p_n\) be the probability of recording \(n\) photons in the dark port, irrespective of the photon count in the other port. Interpret the two nonnegative moment sums in \([0,+\infty]\).
