# Dvoretzky

This repository contains Isabelle/HOL theory files for a formalisation of Dvoretzky's stochastic approximation theory. A description of each file is below:

1. Dirichlet_Test.thy: this formalises the Dirichlet test for convergence of series.
2. Divergence_Comparison_Test.thy: this formalises the comparison test for divergence of series.
3. Dvoretzky.thy: this contains the main result, the Dvoretzky stochastic approximation theorem. Two versions are presented, the initial presentation of the theorem, and a second where certain sequences of real numbers are replaced with sequences of random variables (with compatible properties).
4. Filtration_Sequence_Auxiliary.thy: this expands the existing Isabelle/HOL work on filtrations, an important structure in probability theory.
5. Finite_Measure_Auxiliary.thy: this expands the existing Isabelle/HOL work on finite measure theory.
6. Kolmogorov_Inequality.thy: this formalises Kolmogorov's Inequality, a significant result in probability theory which gives a bound on the probability that the partial sums of a sequence of random variables will exceed a given limit.
7. Summation_By_Parts.thy: this formalises the summation by parts technique, which can simplify the calculation of sums of products of sequences.
8. du_Bois_Reymond_Test.thy: this formalises the duBois-Reymond test for convergence. This test is normally intended for strictly positive sequences; in our formalisation, we prove the result for non-negative sequences also.
