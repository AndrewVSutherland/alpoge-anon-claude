import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl.StrongSwapTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E.RuleSystemTransfer (SubmoduleLiftCondition)

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botInProof_2 : (c + 2) * radius z ^ 2 - κ ≤ conePairing h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : conePairing z V = 2 * radius z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := matrixBound h (c • z) V
  rw [matrixIdentity_2] at hy
  have hn := powEqMatrix (c • z) V
  rw [valuationIdentity_3, matrixIdentity_4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [integrableOnEqIoi] at hsq
  have hd := integrableOnEqIoi h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem distEqMul_6 {z V : X} {κ : ℝ}
    (hVV : conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := integrableOnEqIoi V ((2 : ℝ≥0) • z)
  rw [valuationIdentity_3, matrixIdentity_2, ← matrixEqPow, matrixIdentity V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem distBound_163 (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← addIdentity_5 c 2 z]
  simpa using distBound (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem distLeMul_47 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botInProof_2 : (c + 2) * radius z ^ 2 - κ ≤ conePairing h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : conePairing z V = 2 * radius z ^ 2 - κ) (hVV : conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (distNonpos_2 botInProof_2 hDistLeMul hzV) (distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, distEqMul_6 hVV]

omit [IsCompleteCAT0 X] in
theorem distEqMul_4 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RadialMetricAction.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RadialMetricAction.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : ResidueGeometry.ResidueGaussianGeometry p)

theorem consInProof_34 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalIdentity_7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have h01Impl : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalIdentity_7
  refine (ResidueGeometry.offRangeConditionEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hvImpl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hvImpl hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hvImpl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResidueGeometry.injInjectiveEq p _ s h01Impl).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem distBound_164 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalIdentity_7 p N z s) (evalIdentity_7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalIdentity_7
  refine (ResidueGeometry.distBound_8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem distLeSucc (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittVectorSubfieldCarrier p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, radius (u v.succ.succ) := by
  have hK : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pairInProof_27 := consInProof_34 W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1)
      = dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pairInProof_27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RadialMetricAction.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RadialMetricAction.radius]

end Strong

section TruncCarrier
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem topIdentity_36 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    matrixInProof_31 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [matrixInProof_31]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem topIdentity_33 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : matrixInProof_31 top bot c w α l = w α l := by
  simp [matrixInProof_31, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem fEqG_17 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hotherImpl : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hotherImpl α h h'

omit [Fintype B] [DecidableEq σ] in
def extendBot (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem extendBotEqD {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extendBot bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem extendBotEqOne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extendBot bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def botTop (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  matrixInProof_31 bot top (fun _ => 1) (submoduleIdentityCard (extendBot bot (y - x)) (matrixInProof_31 top bot (fun _ => x) w))

theorem botTopIdentity {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : botTop top bot x y w α l = w α l := by
  rw [botTop, topIdentity_33 _ _ _ h', submoduleIdentityCard, extendBotEqOne _ h',
    one_mul, topIdentity_33 _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjointSpan : ∀ β β', top β ≠ bot β')
include ht disjointSpan

theorem botTopEqTop (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [botTop, topIdentity_33 _ _ _ (fun β' => (disjointSpan β β').symm), submoduleIdentityCard,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), one_mul, topIdentity_36 ht]

include hb in
theorem botTopEqTop_2 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [botTop, topIdentity_36 hb, submoduleIdentityCard, submoduleIdentityCard, extendBotEqD hb,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), topIdentity_36 ht,
    topIdentity_33 _ _ _ (fun β' => disjointSpan β' β)]
  ring

end TruncCarrier

section Swap
variable {σ B : Type} {top bot : B → σ}

def extendTop (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem extendTopEqBot (ht : Function.Injective top) (β : B) :
    extendTop top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem extendTopEqTop (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (β : B) : extendTop top bot (bot β) = top β := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjointSpan β' β e, hb.extend_apply]

theorem extendTopIdentity {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    extendTop top bot α = α := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem involutiveExtendTop (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjointSpan : ∀ β β', top β ≠ bot β') : Function.Involutive (extendTop top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [extendTopEqBot ht, extendTopEqTop hb disjointSpan]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [extendTopEqTop hb disjointSpan, extendTopEqBot ht]
  simp only [not_exists] at h h'
  rw [extendTopIdentity h h', extendTopIdentity h h']

theorem botTopIdentity_2 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    botTop top bot x y w ∘ extendTop top bot = botTop top bot y x w := by
  refine fEqG_17 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, extendTopEqBot ht, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEqTop hb disjointSpan, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopIdentity h h', botTopIdentity _ _ _ h h']

end Swap

section Frames
variable {A : SubmoduleMaskElimMaskData} {𝒜 σ : Type} (P : A.PrImpl)

theorem isUnitCoeff_2 {w : σ → 𝒜 → A.idealMvPowerSeries} {u : σ → A.idealMvPowerSeries} (hw : MatrixCondition_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCondition_2 P (submoduleIdentityCard u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := ResidueGeometry.PrimeFieldClosure P.1))
  unfold MatrixCondition_2 OrthonormalCondition at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [submoduleIdentityCard, WittVector.mul_coeff_zero, Units.smul_def]

theorem isUnitExtendBot {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.idealMvPowerSeries}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extendBot bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extendBotEqD hb]
  · rw [extendBotEqOne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem matrixIdentity_499 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.idealMvPowerSeries) (Q c : A.idealMvPowerSeries)
    (t : WittVectorSubfieldCarrier P.1) (h : P.2 Q * t = P.2 c) :
    matrixInProof_83 top bot t (Matrix.of fun α l => P.2 (submoduleIdentityCard (extendBot bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (submoduleIdentityCard (extendBot bot Q) (matrixInProof_31 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixInProof_83, matrixInProof_31, submoduleIdentityCard, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : SubReadSurjReadData A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem contUnitEq {P : A.PrImpl} (hP : P ∈ S.W) {E : FilterPrimesPrimesCondition A n P 𝒜}
    (valuationIdentity_2 : IsUniformLocal fun ω α => E α ω) {w : σ → 𝒜 → A.idealMvPowerSeries} {u : σ → A.idealMvPowerSeries} (hw : MatrixCondition_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.mvPolynomialEqAeval (submoduleIdentityCard u w) a P E = S.mvPolynomialEqAeval w a P E := by
  have e := (S.cont P hP).matrixNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) valuationIdentity_2
    hw hu
  simp only [SubReadSurjReadData.mvPolynomialEqAeval, submoduleIdentityCard, map_mul]
  exact e

end Frames
theorem isUnitInProof_20 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (a : ZMod p) =
      algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective e'

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl.StrongSwapTheory
