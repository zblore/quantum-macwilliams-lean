# Independent floating-point check of the identities proved in Lean (not part of the proof).
# Run: python checks/numerical_check.py   (needs numpy). Prints 'worst relative error' at the end.
# Numerical check of the quantum MacWilliams identities (Rains 1998 Thm 7 / Thm 18,
# Shor-Laflamme 1997 eq. 6), the subset forms (Rains Thm 3/4/12/15) and Thm 2/16.
import itertools, numpy as np, sys
from math import comb
rng = np.random.default_rng(1)

def weyl(D):
    w = np.exp(2j*np.pi/D)
    X = np.roll(np.eye(D), 1, axis=0)          # X|j> = |j+1>
    Z = np.diag([w**j for j in range(D)])
    ops = []
    for a in range(D):
        for b in range(D):
            ops.append(((a,b), np.linalg.matrix_power(X,a) @ np.linalg.matrix_power(Z,b)))
    return ops

def pauli():
    I=np.eye(2); X=np.array([[0,1],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1])
    return [((0,0),I),((1,0),X),((1,1),Y),((0,1),Z)]

def kron_all(ms):
    out = np.array([[1.0+0j]])
    for m in ms: out = np.kron(out, m)
    return out

def enumerators(M1, M2, basis, n):
    D = basis[0][1].shape[0]
    A = np.zeros(n+1, complex); B = np.zeros(n+1, complex)
    AS = {}; BS = {}
    for combo in itertools.product(range(len(basis)), repeat=n):
        E = kron_all([basis[c][1] for c in combo])
        supp = frozenset(i for i,c in enumerate(combo) if basis[c][0] != (0,0))
        Ed = E.conj().T
        a = np.trace(E@M1)*np.trace(Ed@M2)
        b = np.trace(E@M1@Ed@M2)
        A[len(supp)] += a; B[len(supp)] += b
        AS[supp] = AS.get(supp,0)+a; BS[supp] = BS.get(supp,0)+b
    return A, B, AS, BS

def poly(C, x, y, n): return sum(C[d]*x**(n-d)*y**d for d in range(n+1))

def ptrace_keep(M, keep, n, D):
    # trace out sites not in keep; returns operator on kept sites (in order)
    T = M.reshape([D]*n*2)
    idx_in = list(range(n)); idx_out = list(range(n,2*n))
    letters = 'abcdefghijklmnopqrstuvwxyz'
    lin = [letters[i] for i in range(n)]; lout = [letters[n+i] for i in range(n)]
    for i in range(n):
        if i not in keep: lout[i] = lin[i]
    res_in = [lin[i] for i in sorted(keep)]; res_out = [lout[i] for i in sorted(keep)]
    expr = ''.join(lin)+''.join(lout)+'->'+''.join(res_in)+''.join(res_out)
    R = np.einsum(expr, T)
    k = len(keep)
    return R.reshape(D**k, D**k)

def rand_op(N): return rng.normal(size=(N,N))+1j*rng.normal(size=(N,N))

worst = 0.0
def chk(name, a, b):
    global worst
    err = abs(a-b)/(1+abs(a)+abs(b))
    # NaN or inf fails: a comparison with NaN is false, so `err > 1e-9` alone would pass it.
    if not (np.isfinite(a) and np.isfinite(b) and np.isfinite(err)) or err > 1e-9:
        print("FAIL", name, a, b); sys.exit(1)
    worst = max(worst, err)

for D, n in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,2),(5,2)]:
    basis = pauli() if D==2 else weyl(D)
    for trial in range(3):
        M1, M2 = rand_op(D**n), rand_op(D**n)
        A,B,AS,BS = enumerators(M1,M2,basis,n)
        for (x,y) in [(0.3,1.7),(1.0,0.0),(-0.6,2.2),(1.1+0.4j,0.2-0.9j)]:
            # Rains Thm 7 / 18
            chk(f"Thm18 D={D} n={n}", poly(A,x,y,n), poly(B,(x+(D*D-1)*y)/D,(x-y)/D,n))
            # inverse direction (Shor-Laflamme direction, unnormalised): B(x,y) = D^-n A(x+(D^2-1)y, x-y)
            chk("inverse", poly(B,x,y,n), D**(-n)*poly(A,x+(D*D-1)*y,x-y,n))
        # Shor-Laflamme eq (6), normalised, qubits (D generalisation in brackets)
        t1,t2,t12 = np.trace(M1),np.trace(M2),np.trace(M1@M2)
        An, Bn = A/(t1*t2), B/t12
        for z in [0.37, -0.2, 1.3]:
            chk("SL eq6", poly(Bn,1,z,n), t1*t2/(D**n*t12)*(1+(D*D-1)*z)**n*poly(An,1,(1-z)/(1+(D*D-1)*z),n))
        # Krawtchouk coefficient form: B_d = D^-n sum_j K_d(j) A_j
        for d in range(n+1):
            Kd = lambda j: sum((-1)**s*(D*D-1)**(d-s)*comb(j,s)*comb(n-j,d-s) for s in range(d+1))
            chk("kraw", B[d], D**(-n)*sum(Kd(j)*A[j] for j in range(n+1)))
        # Rains Thm 3/12 + 4/15: A'_S = Tr(Tr_{S^c}M1 Tr_{S^c}M2) = D^-|S| sum_{T subset S} A_T, B'_S = A'_{S^c}
        for k in range(n+1):
            for S in itertools.combinations(range(n),k):
                S=frozenset(S); Sc=frozenset(range(n))-S
                Ap = np.trace(ptrace_keep(M1,S,n,D)@ptrace_keep(M2,S,n,D))
                Bp = np.trace(ptrace_keep(M1,Sc,n,D)@ptrace_keep(M2,Sc,n,D))
                subs = [frozenset(T) for r in range(len(S)+1) for T in itertools.combinations(sorted(S),r)]
                chk("Thm4 A", Ap, D**(-len(S))*sum(AS.get(T,0) for T in subs))
                chk("Thm4 B", Bp, D**(-len(S))*sum(BS.get(T,0) for T in subs))
    # Thm 2/16: K B_i >= A_i >= 0 for projector of rank K (random code).
    # Explicit checks, not assert, so that `python -O` cannot skip them.
    def need(ok, *info):
        if not ok: print("FAIL", *info); sys.exit(1)
    for K in range(1, D**n+1):
        Q,_ = np.linalg.qr(rand_op(D**n)); V = Q[:, :K]; P = V@V.conj().T
        A,B,_,_ = enumerators(P,P,basis,n)
        for i in range(n+1):
            need(np.isfinite(A[i]) and np.isfinite(B[i]), "Thm16 finite", D, n, K, i, A[i], B[i])
            need(abs(A[i].imag)<1e-9 and abs(B[i].imag)<1e-9, "Thm16 real", D, n, K, i, A[i], B[i])
            need(A[i].real > -1e-9 and K*B[i].real - A[i].real > -1e-9, "Thm16", D, n, K, i, A[i], B[i])
        if K==1: need(np.allclose(K*B, A), "Thm16 K=1", D, n)
    print(f"D={D} n={n} ok")
print("worst relative error", worst)
