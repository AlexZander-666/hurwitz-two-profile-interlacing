# Strict interlacing for two genus-two deformed monotone Hurwitz polynomials

For the connected genus-two bt-monotone Hurwitz polynomials of profiles (3,2) and (4,2), every real parameter b≠−1 gives strictly alternating nonzero roots and a common simple root at zero. In increasing order the real roots satisfy q₁<p₁<q₂<−1<q₃<p₃<q₄<0. The fourth and fifth roots of the two respective rows equal zero. At b=−1 both original rows vanish.

The two polynomials sum the weights of connected monotone matching factorizations, normalized by 1/6 and 1/8. Their word lengths are 9 and 10. A separate implementation checks 116 coefficients against the reduced cut–join–flip recurrence. With x=b²/(1+b), five explicit sign inequalities for reciprocal polynomials prove the order on the two parameter components. The 7,003 and 72,040 reachable matching states connect the numerical entries to the original sums in Lean.

Coulter and Do’s checks already include the two profiles at nine selected b values. The exact all-real result covers one edge of their Conjecture 4.22. The published unitary specialization and the all-genus univariate census are credited in the paper. [Original conjectures](https://arxiv.org/html/2506.04002v1#S4.SS3) · [Prior work](PRIOR-ART.md)

~~~sh
python3 -IBu reduced_parameter.py --compare-pairs pair-counts.json
python3 -IBu dag/certificate.py
python3 -IBu paper/reproduce.py
(cd formal && lake exe cache get)
bash verify.sh 3
~~~

Python 3 runs the certificate. The named PDF uses TeX Live 2026. The Lean 4.33.1 project locks its Mathlib dependencies. Bowen Zuo, East China University of Science and Technology, is the sole author of the tagged releases and takes responsibility for them. ChatGPT assisted with derivation, verification, formalization and drafting. Version 1.0.0 candidate, 26 November 2026. [Paper](paper/main.pdf) · [TeX source](paper/arxiv-source.zip) · [Software and manuscript rights](LICENSE-SCOPE.md)

## Authorship

The tagged release v1.0.0 lists Bowen Zuo as sole author. It remains unchanged and may be cited as it is. The manuscript prepared for journal submission lists Bowen Zuo and Xiaojuan Luo as authors and identifies Xiaojuan Luo as the corresponding author. Both authors are affiliated with East China University of Science and Technology.
