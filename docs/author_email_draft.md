# Local email draft

**To** Ashkan Soleymani, Patrick Jaillet, and Gabriele Farina

**Subject** A matching lower bound for Algorithm 2 in your symmetric Nash paper

Dear Ashkan, Patrick, and Gabriele,

I have written a follow-up to *Breaking the 1/3 Barrier for Approximate Nash Equilibria in Symmetric Bimatrix Games*. I wanted to share the construction because it identifies where the regret budget in your Algorithm 2 becomes tight.

For fixed horizon K and offset D = m − 1, the smallest guaranteed target is the minimum of your error fractions over prefixes 0 through K, when that target is used throughout the algorithm. For every smaller positive target, one rational game forces all feasible repair-column choices past every stopping test. At K = 32 and m = 23, for instance, prefix 31 improves the guaranteed target from 429/1447 to 831/2803. The infimum over finite schedules remains 1 − 1/√2.

A second game defeats both the entire convex hull of the generated directions and every strategy on at most five actions, even at the limiting target. The distinction that interests me most is what happens during generation. On one example the row optimum of a low-valued restricted game already gives regret 1/4. Testing that row can be blocked by changing the parameters, but using it to steer the next restricted LP is still open.

I would welcome your thoughts on the interpretation of the feasible-column rule in v1, or pointers to related work on adaptive repairs.

Best,

Yuanhongde Wang

[ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)
