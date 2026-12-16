module

public import P.GaloisReductionEstimates.UniformModularVariables.DistLeAdd2
public import P.GaloisReductionEstimates.UniformModularVariables.LtDefEmbedding

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

def finRangeReverse {K : Type} [Field K] (W : GaussianGeometry K) {r : ℕ} (B : Fin (r + 1) → FamElimInrDepNilData) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => toExtLeMatrix W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem distBoundPseudoMetricSpace.distBound_125 {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, hstepImpl, a => by simp
  | m + 1, f, hf, Z, e, hstepImpl, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := distBoundPseudoMetricSpace.distBound_125 m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using hstepImpl (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := hstepImpl (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem distLeSum_13 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroFreeHalfPlane.MeasurableCondition n (A x)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ x, ∀ μ ∈ windowRange p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → FamElimInrDepNilData) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, MixedSampleSpace → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, MixedSampleSpace → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (entropyFiltration W (G l)) (entropyFiltration W (G' l)) ≤ η₁ l)
    {T : MixedSampleSpace → Θ} {E : MixedSampleSpace → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, IsDeterminedBy T (G' l))
    (hlowImpl : ∀ l, IsDeterminedBy (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, IsUniformLocal (pairVariables (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (hyBImpl : ∀ l, ∃ y₀ : W.M.F, (B l).subringInProof_3 y₀ ∧
      dist (ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (algebraMapInProof_155 : ∀ l, ∃ z₀ : W.M.F, (B l).subalgebraMvPolynomial W z₀ ∧
      dist (ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (finRangeReverse W B ϱ (ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (ZeroFreeHalfPlane.Cone.lNeCard S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have hDistGtToNNReal : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (toExtLeMatrix W (B l) ϱ a) (toExtLeMatrix W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold toExtLeMatrix
    have h1 := distBound (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).existsCharZeroIsAlgClosed W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).existsCharZeroIsAlgClosed W)
    have h2 := distBound a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with hZImpl
  have key := distBoundPseudoMetricSpace.distBound_125 (r + 1) (fun l => toExtLeMatrix W (B l) ϱ) hDistGtToNNReal Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => TrueIffOfBijectiveApplyTheory.distLeAdd_28 S hA hLamBound_3 B G hG G' η₁ η₂ h₁ hT hlowImpl hU u φ hφ hyBImpl algebraMapInProof_155 l)
    (Z (r + 1))
  have hInrEqElim : Z (r + 1) = ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [hZImpl]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have hZ0 : Z 0 = ZeroFreeHalfPlane.Cone.lNeCard S n A E := by
    simp only [hZImpl, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hInrEqElim, hZ0] at key
  exact key

end ArtinLSeries.GaloisConjugateShifts
