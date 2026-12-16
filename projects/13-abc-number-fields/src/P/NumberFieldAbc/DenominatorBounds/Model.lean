import P.AbcPolynomialMethod.WittCoordinatePolynomials.Point

section

noncomputable section
namespace Arithmetic.V.PairForm
open AbcStatement NumberField Height Real Module MvPolynomial

def specIdentity_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure UniformlyEncardCondition (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  measurableSetLeVolume : ℕ
  algebraMapIff : ℕ
  chartImpl : Fin measurableSetLeVolume → Fin (P.M + 1)
  s : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartImpl t = b, specIdentity_3 P b (r t * s t) = den
  c : Fin measurableSetLeVolume → Fin N → Fin algebraMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin measurableSetLeVolume → Fin algebraMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specIdentity_3 P (chartImpl t) (s t) * (f i / P.x (chartImpl t) ^ k) =
    ∑ a, specIdentity_3 P (chartImpl t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * u t a l i = specIdentity_3 P (chartImpl t) p ∧
    specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specIdentity_3 P (chartImpl t) p'

def normFinrank {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure ModelInProof {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  inlEqValueNonpos_2 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  algebraMapMembership : ∀ b c, ι c ∈ P.chart b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aevalEqPolynomial j (z i.succ.castSucc) = if i = j then 1 else 0

end Arithmetic.V.PairForm
