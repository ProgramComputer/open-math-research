"""All output weights in one smooth objective-gap PEP. Numerical, no proof."""
import cvxpy as cp
import numpy as np
import argparse


def sym(a, b):
    return (np.outer(a, b) + np.outer(b, a)) / 2


def data(h):
    n = len(h)
    m = n + 1
    e = np.eye(m)
    zero = np.zeros(m)
    g = list(e[1:]) + [zero]  # history before N, then minimizer
    x = [e[0]]
    for i in range(n):
        x.append(x[-1] - h[i] * g[i])
    y = [x[i] - g[i] for i in range(n)] + [zero]
    A = {(i, j): sym(g[j], y[i]-y[j]) for i in range(m) for j in range(m) if i != j}
    return e, np.array(x), np.array(y), A


def best(h, mode='convex', solver='CLARABEL'):
    n = len(h)
    m = n + 1
    e, x, y, A = data(h)
    weight = cp.Variable(m)
    b = cp.Variable(m, nonneg=True)
    tau = cp.Variable(nonneg=True)
    flow = cp.Variable((m,m), nonneg=True)
    constraints = [cp.sum(weight)==1, cp.sum(b)==1,
                   cp.diag(flow)==0, cp.sum(flow,axis=0)-cp.sum(flow,axis=1)==b-e[-1]]
    if mode == 'convex':
        constraints.append(weight>=0)
    elif mode == 'last':
        constraints.append(weight==e[-1])
    elif mode != 'affine':
        raise ValueError(mode)
    c = cp.reshape(x.T @ weight - y.T @ b, (m,1),order='C')
    Q = tau*sym(e[0],e[0]) + sum(flow[i,j]*M for (i,j),M in A.items())
    constraints.append(cp.bmat([[Q,c],[c.T,np.array([[2.]])]]) >> 0)
    problem = cp.Problem(cp.Minimize(tau),constraints)
    problem.solve(solver=solver)
    return problem.status, tau.value, weight.value, b.value, flow.value


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('steps',nargs='+',type=float)
    parser.add_argument('--solver',default='CLARABEL')
    args = parser.parse_args()
    assert min(args.steps)>0
    np.set_printoptions(precision=6,suppress=True)
    print('h',args.steps, 'B',1/(2+4*sum(args.steps)))
    for mode in ('last','convex','affine'):
        status, tau, w, b, flow = best(args.steps, mode, args.solver)
        print(mode,status,tau,'\nw',w,'\nb',b)
