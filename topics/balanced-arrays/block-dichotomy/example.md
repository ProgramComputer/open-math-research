# A finite witness at 100 rows and 29 columns

Take three special columns with cap two and $L$ ordinary columns. At height 100 the degree is 40. At index 39 the ordinary log-concavity inequality first fails at $L=26$ and fails at every larger width. This is a threshold for **one inequality** at these parameters. It makes no assertion about the first occurrence of nonreal zeros.

[Exact integer checker](check.py) · [All 41 coefficients at width 26 and both positive differences](example.json) · [General proof](proof.md)

Let $w_{k,s}$ count special blocks of quota $k$ occupying exactly $s$ rows. The count is

$$
a_k(L)=\sum_{s=0}^{100}w_{k,s}\binom{100-s}{k}^{L}.
$$

The checker computes every $w_{k,s}$ by two methods.

1. Choose the first two column sets with intersection size $c$. The third avoids that intersection. If it uses $u$ rows of their symmetric difference, the three columns occupy $3k-c-u$ rows. This gives the term

$$
\binom{100}{k}\binom{k}{c}\binom{100-k}{k-c}
\binom{2k-2c}{u}\binom{100-2k+c}{k-u}.
$$

2. On a prescribed $s$-set, inclusion–exclusion over the forbidden triple intersections gives $\sum_j(-1)^j\binom{s}{j}\binom{s-j}{k-j}^3$. Subtract the contributions of all proper supports and multiply by $\binom{100}{s}$.

For quotas $38,39,40$ the maximum bases in the count are $962598,820,1$. The checker verifies $a_{39}(L)^2\ge a_{38}(L)a_{40}(L)$ for $1\le L\le25$ and the stronger reverse comparison

$$
w_{38,57}\cdot 962598^{26}\cdot w_{40,60}>a_{39}(26)^2.
$$

Increasing $L$ by one multiplies this lower bound for the outer product by $962598$. The middle square grows by at most $820^2=672400$. Thus all subsequent widths fail. This exact computation is separate from the general Lean proof.

The checker also compares both methods with direct labeled row enumeration for $0\le n\le5$ and $1\le L\le2$. Run with Python 3.10 or later from this directory.

~~~sh
python3 -I check.py > /tmp/blocks-example.json
cmp example.json /tmp/blocks-example.json
~~~
