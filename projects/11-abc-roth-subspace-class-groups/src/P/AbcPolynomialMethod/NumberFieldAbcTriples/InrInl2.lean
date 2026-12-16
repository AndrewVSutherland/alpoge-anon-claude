import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInl
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
def logInProof_105 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def logInProof_100 (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def logInProof_21 (N q t : ℕ) : ℕ := logInProof_105 N t ^ 2 * logInProof_100 N q - 1
def logInProof_23 (N q t : ℕ) : ℕ := logInProof_105 N t ^ 2 * logInProof_100 N q - logInProof_105 N t * logInProof_100 N q - 1
def logInProof_112 (N q t : ℕ) : ℕ := 3 * logInProof_105 N t * logInProof_100 N q + 1
def logInProof_94 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (logInProof_23 N q t + logInProof_112 N q t) + 1
def logInProof_18 (N q d t : ℕ) : ℕ := 4 * logInProof_21 N q t + 8 * logInProof_94 N q d t + 5
def logInProof_5 (N q d t : ℕ) : ℕ := d * (N * (logInProof_23 N q t + logInProof_112 N q t) ^ 2 + 1)
def logInProof_95 (N q d t : ℕ) : ℕ := N * (logInProof_23 N q t + logInProof_112 N q t) * logInProof_18 N q d t
def mvPolynomialSupport (N q t : ℕ) : ℕ := 16 * N * logInProof_21 N q t * (t + 1)
def toFunInvFun_3 (N q t : ℕ) : ℕ := (mvPolynomialSupport N q t - logInProof_21 N q t) * logInProof_23 N q t
def logInProof_53 (N q d t : ℕ) : ℕ := (2 * logInProof_95 N q d t) ^ 4 ^ logInProof_21 N q t + (logInProof_21 N q t + 1) * logInProof_95 N q d t
def logInProof_70 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * logInProof_18 N q d t * (2 * logInProof_94 N q d t * logInProof_5 N q d t + 2 * logInProof_94 N q d t) + logInProof_18 N q d t +
    2 * logInProof_53 N q d t * N)
def logInProof_71 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * logInProof_53 N q d t
  | j + 2 => logInProof_71 N q d t u (j + 1) + logInProof_53 N q d t +
      (d - 1) * (4 * (logInProof_71 N q d t u (j + 1) + logInProof_53 N q d t) + 2 + logInProof_70 N q d t u)
def logInProof_75 (N q d t u j : ℕ) : ℕ := 4 * (logInProof_71 N q d t u (j - 1) + logInProof_53 N q d t) + 2 + logInProof_70 N q d t u
def logInProof_49 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => logInProof_18 N q d t
  | j + 1 => logInProof_75 N q d t u (j + 2)
def logInProof_120 (N q d t : ℕ) : ℕ :=
  4 * logInProof_94 N q d t * logInProof_5 N q d t + toFunInvFun_3 N q t * q * N + 4 * logInProof_94 N q d t + 4 * N + 4
def traceEqMul (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + logInProof_21 N q t + mvPolynomialSupport N q t + logInProof_94 N q d t + logInProof_18 N q d t + logInProof_5 N q d t + toFunInvFun_3 N q t + logInProof_95
      N q d t +
    logInProof_53 N q d t + logInProof_70 N q d t u + logInProof_71 N q d t u (d + 1) + logInProof_75 N q d t u (d +
        1) + logInProof_120 N q d t + 10) ^ 8

def inlInr_65 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : InrCarrier N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * logInProof_94 N q d t + 1 / (2 * logInProof_5 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * logInProof_94 N q d t + c ρ i + 1 / (2 * logInProof_5 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * logInProof_94 N q d t - (logInProof_23 N q t * ∑ i, c ρ i + N * logInProof_112 N q t) + 1 / (2 * logInProof_5 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * logInProof_94 N q d t : ℝ), (2 * logInProof_94 N q d t + 1 / (2 * logInProof_5 N q d t)) * logInProof_5 N q d t + 2 * logInProof_94 N q d
        t, logInProof_120 N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, logInProof_120 N q d t, logInProof_120 N q d t] : Fin 8 → ℝ) k
  | _ => logInProof_120 N q d t

def logInProof_89 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * logInProof_94 N q d t * logInProof_5 N q d t + logInProof_94 N q d t + 1) * logInProof_18 N q d t
  | j + 1 => d * (logInProof_18 N q d t * ((2 * logInProof_94 N q d t + 1 / (2 * logInProof_5 N q d t)) * logInProof_5 N q d t + 2 * logInProof_94 N q
      d t) +
      logInProof_53 N q d t * N) + (1 + 1 / (4 * d)) * h' * logInProof_71 N q d t u (j + 2)

end ExplicitBounds.SubspaceTheorem
