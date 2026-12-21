# Universal 4×4 matrix multiplication

Can two 4×4 matrices be multiplied with 48 bilinear products using integer coefficients? See the [open problem](https://proofxiv.org/problems/rank-48-algorithm-for-4x4-matrix-multiplication-over-all-rings). This project investigates the local question of how many complete terms of AlphaTensor’s 47-product binary decomposition a proposed integer formula could preserve modulo two. It does not settle the unrestricted question.

Revision 2 also considers the rational 48-product scheme in the [Lille catalogue](https://fmm.univ-lille.fr/4x4x4.html). Under simultaneous rational sandwich transformations and termwise rescaling, what is the maximum number of its terms that can be made integral? Can those terms be completed to a 48-product integer formula? We solve the maximum-retention question and give an equivalent smaller problem for completion at the maximum.

Revision 3 asks whether the compressed tensor S in Section 8 admits a decomposition into 15 or 16 integer products. We exclude 15 by a binary lower bound and give necessary conditions on 16.

Revision 4 resolves the residual question negatively by proving a binary rank lower bound of 17. It follows that a 48-product integer algorithm can retain at most 31 of the Lille terms under the stated transformations. The unrestricted question remains open.

Revision 5 asks whether retaining 31 terms can leave only 17 products to find. Under the transformations of Section 6, at least 18 are necessary. The argument also excludes retaining 28, 29 or 30. There are 192 remaining candidate omission sets at 27. Their feasibility and the unrestricted question remain unresolved.

Revision 6 asks whether any of those 192 cases admits 21 integer products. Theorem 7 reduces their binary feasibility to one common problem and gives 159 smaller necessary alternatives. The integer problem is still open.

Revision 7 classifies the 159 shifted problems by checking all 255 nonzero masks. Two admit 16-product decompositions. None extend through the five-pivot construction. The core has exact integer rank 17, and a scheme of length 48 can keep at most 26 reference terms under Section 6. The unrestricted problem remains open.
