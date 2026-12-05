from itertools import islice
from components import laguerre_numerator, rows, witness_grid


def check_extension():
    points = list(islice(witness_grid(), 300))
    for cap in range(39, 85):
        for n, p in rows(cap, cap // 3 + 9):
            if 3 * n - 2 <= cap:
                continue
            for a, b in points:
                value = laguerre_numerator(p, a, b)
                if value < 0:
                    print(cap, n, a, b, value, flush=True)
                    break
            else:
                continue
            break
        else:
            raise RuntimeError(f"No witness for cap {cap}")


if __name__ == "__main__":
    check_extension()
