# Using the packet index to improve Gaussian sensor scheduling

Disproof of [Vasconcelos and Mitra, Remark 3](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4). See [sources and scope](literature.md). [Independent review](blind-review.md) · [Checked Lean proof](lean/GaussianResolution.lean).

Let $X,Y$ be independent standard normal readings. The packet consists of a sensor index and its unmodified reading. The max rule sends the larger absolute reading, breaking ties in favor of the first, and the receiver sets the missing value to zero. This gives squared error $\min(x^2,y^2)$.

Fix $b=1/4$. Outside $Q=[-b,b]^2$ keep this rule. Inside $Q$ send the first reading if the signs agree and the second otherwise. Count zero as positive. The receiver knows it is inside exactly when the reading has magnitude at most $b$. It reproduces that reading and estimates the other by $b/2$ times the observed sign for the first index and its negative for the second. Both maps are Borel. The packet has exactly the form in (5).

Write $f(t)=(|t|-b/2)^2$. On $Q$, the losses at $(x,y)$ and $(y,x)$ add to $f(x)+f(y)$, since interchange preserves sign agreement and switches the omitted value. Thus the competing loss has uniform average $b^2/12$ on the square. The old loss is at least $x^2y^2/b^2$, of uniform average $b^2/9$. The joint density times $2\pi$ lies between $1-b^2=15/16$ and one on $Q$. Consequently the old expected cost exceeds the new cost by at least

$$
\frac{4b^4}{2\pi}\left(\frac{15}{16\cdot 9}-\frac1{12}\right)
=\frac1{6144\pi}.
$$

The policies agree off $Q$. The exact Gaussian comparison refutes global optimality. It preserves the separate best-response results because both maps change.
