import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace SubmoduleZModCondition_5

variable {p : ℕ} [Fact p.Prime]

theorem isUnitWittVector {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittVectorSubfieldCarrier p)}
    (hM : IsUnit M.det) : OrthonormalCondition M := by
  have hdetImpl : IsUnit ((WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetImpl)
  unfold OrthonormalCondition
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrixDiagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittVectorSubfieldCarrier p}
    (hd : ∀ r, IsUnit (d r)) :
    OrthonormalCondition (Matrix.diagonal d) :=
  isUnitWittVector (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem isUnitInProof_21 {v : WittVectorSubfieldCarrier p} (hvImpl : (p : WittVectorSubfieldCarrier p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hvImpl
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem subMembershipBound_3 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : subMembership f (m + c) ≤ subMembership f m := by
  unfold subMembership
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrixTransvection_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : WittVectorSubfieldCarrier p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittVectorSubfieldCarrier p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLogBound_51 : l = y
      · subst hLogBound_51; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLogBound_51, Ne.symm hl, Ne.symm hLogBound_51]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def transvectionInProof_2 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittVectorSubfieldCarrier p)ˣ) : ρ → WittVectorSubfieldCarrier p :=
  fun r => if r = x then (v : WittVectorSubfieldCarrier p) else if r = y then ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) else 1

theorem matrixIdentity_395 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (WittVectorSubfieldCarrier p)ˣ) :
    Matrix.diagonal (transvectionInProof_2 x y v) = Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) *
          (Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hvImpl : (v : WittVectorSubfieldCarrier p) * ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionInProof_2,
          Matrix.diagonal_apply]
    by_cases hLogLeLx : l = x
    · rw [hLogLeLx]; simp [hxy.symm]
    · by_cases hLogBound_51 : l = y
      · rw [hLogBound_51]; simp [hxy, hvImpl]
      · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
  · by_cases hryImpl : r = y
    · rw [hryImpl]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionInProof_2,
            Matrix.diagonal_apply]
      by_cases hLogLeLx : l = x
      · rw [hLogLeLx]; simp [hxy.symm]
      · by_cases hLogBound_51 : l = y
        · rw [hLogBound_51]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hryImpl,
        transvectionInProof_2, Matrix.diagonal_apply, Matrix.one_apply, hrx, hryImpl, ite_false]

section PairingsCancelOnSteps

variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def DifferentiableOnIccCondition (M : Matrix ρ ρ (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) → ξ E M b = ζ E b

def MatrixSubmoduleCondition_15 : Prop :=
  ∀ M : Matrix ρ ρ (WittVectorSubfieldCarrier p), DifferentiableOnIccCondition ζ ξ b M →
      ∀ (Z : ρ → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix ρ ρ (WittVectorSubfieldCarrier p)),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z (M * w) b = ξ Z w b

def SubfieldSubMembershipCondition : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : ResidueGeometry.PrimeFieldClosure p), x ≠ y →
    (∀ m, subMembership (fun j => b (x, j)) (m + c) ≤ subMembership (fun j => b (y, j)) m) →
    ∀ E : ρ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x (1 : WittVectorSubfieldCarrier p) +
        ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : WittVectorSubfieldCarrier p) : ρ → WittVectorSubfieldCarrier p))) b = ζ E b

variable {ζ ξ b}

theorem baseInProof_10 (h : BaseSubmoduleZModRuleData ζ ξ) : DifferentiableOnIccCondition ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem DifferentiableOnIccCondition.mul (hR : MatrixSubmoduleCondition_15 ζ ξ b) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableOnIccCondition ζ ξ b M)
    (hM' : DifferentiableOnIccCondition ζ ξ b M') : DifferentiableOnIccCondition ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isUnitWittVector hM'.1)]; exact hM'.2 E hE⟩

theorem DifferentiableOnIccCondition.transvectionInProof (h : BaseSubmoduleZModRuleData ζ ξ) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableOnIccCondition ζ ξ b M)
    (hdetImpl : IsUnit M'.det)
    (hc : ∀ x y, (p : WittVectorSubfieldCarrier p) ^ n ∣ M x y - M' x y) : DifferentiableOnIccCondition ζ ξ b M' :=
  ⟨hdetImpl, fun E hE => (h.congr E M M' b hE (isUnitWittVector hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem matrixTransvection_3 (hS : SubfieldSubMembershipCondition ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : ResidueGeometry.PrimeFieldClosure p) : DifferentiableOnIccCondition ζ ξ b (Matrix.transvection x y
        ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrixTransvection_2 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact subMembershipBound_3 _ m c) E hE

theorem matrixTransvection (h : BaseSubmoduleZModRuleData ζ ξ) (hR : MatrixSubmoduleCondition_15 ζ ξ b) (hS : SubfieldSubMembershipCondition ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : WittVectorSubfieldCarrier p) :
        DifferentiableOnIccCondition ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : WittVectorSubfieldCarrier p,
      DifferentiableOnIccCondition ζ ξ b (Matrix.transvection x y ((p : WittVectorSubfieldCarrier p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (baseInProof_10 h).transvectionInProof h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                          isUnit_one) fun r l => ?_
    have hdvd : (p : WittVectorSubfieldCarrier p) ^ n ∣ (p : WittVectorSubfieldCarrier p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := ArithmeticAllDegreesFormCondition_3.zDivisibility
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : WittVectorSubfieldCarrier p) ^ j * s =
        (p : WittVectorSubfieldCarrier p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : WittVectorSubfieldCarrier p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (matrixTransvection_3 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem matrixDiagonal_3 (h : BaseSubmoduleZModRuleData ζ ξ) (hR : MatrixSubmoduleCondition_15 ζ ξ b) (hS : SubfieldSubMembershipCondition ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (WittVectorSubfieldCarrier p)ˣ) :
        DifferentiableOnIccCondition ζ ξ b (Matrix.diagonal (transvectionInProof_2 x y v)) := by
  have T := matrixTransvection h hR hS hxy hb
  have T' := matrixTransvection h hR hS hxy.symm fun j => (hb j).symm
  rw [matrixIdentity_395 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem matrixGtProd_2 (h : BaseSubmoduleZModRuleData ζ ξ) (hR : MatrixSubmoduleCondition_15 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → WittVectorSubfieldCarrier p)
    (hf : ∀ k ∈ s, DifferentiableOnIccCondition ζ ξ b (Matrix.diagonal (f k))) :
    DifferentiableOnIccCondition ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baseInProof_10 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end PairingsCancelOnSteps

section Points

variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}

def transvectionInProof_3 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Ultralimits.cardEqT σ n κ (β, j) (β, j') * a (β, j')

def frameInProof_41 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def elimInProof_87 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def elimInProof_52 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem valueEqZero_436 (hsmulImpl : SubmoduleZModCondition_12 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix ρ A (WittVectorSubfieldCarrier p)) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    (hw : OrthonormalCondition w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hsmulImpl Z w 0 0 hZImpl hw
    _ = 0 := zero_smul' _

theorem submatrixMatrixEq (hsub : SubmoduleZModCondition_17 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) {w w' : Matrix ρ A (WittVectorSubfieldCarrier p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (mulLeAdd : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hsmImpl : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (mulLeAdd t) l
  exact (hsub Z w e b hZImpl hw hb).trans ((congrArg (fun M => ξ Z M _) hsmImpl).trans
      (hsub Z w' e b hZImpl hw' hb).symm)

theorem elimEqMatrix_2 (h : BaseSubmoduleZModRuleData ζ ξ) (hsub : SubmoduleZModCondition_17 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n))
        (hE : IsUniformLocal (fun ω α => E α ω))
    (hEV : IsUniformLocal (fun ω α => Sum.elim E V α ω)) {d : σ → WittVectorSubfieldCarrier p} {g : B → WittVectorSubfieldCarrier p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (frameInProof_41 a) =
        ξ E (Matrix.diagonal d) a := by
  have torsionPoints : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hEV (matrixDiagonal torsionPoints)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : IsUniformLocal (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hpullImpl := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hEV hLU (matrixDiagonal hd)
  simp only [hLE] at hpullImpl
  refine (Eq.trans ?_ hpullImpl.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem sumEqMin {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Ultralimits.cardEqT ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Ultralimits.cardEqT, Ne.symm hr']]

theorem elimInProof_88 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (elimInProof_87 (B := Fin N) a t x : ℝ) * Ultralimits.cardEqT (σ ⊕ σ × Fin N) n κ x y *
      elimInProof_87 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * transvectionInProof_3 κ a := by
  rw [sumEqMin, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [elimInProof_87, transvectionInProof_3, Ultralimits.cardEqT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem matrixIdentity_459 {ρ : Type} [DecidableEq ρ] {f f' : ρ → WittVectorSubfieldCarrier p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem powBoundInProof_483 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem onePointLeCard {κ : ℝ} (h : BaseSubmoduleZModRuleData ζ ξ) (haddImpl : SubmoduleZModCondition_11 ξ) (hsmulImpl : SubmoduleZModCondition_12 ξ)
    (hsub : SubmoduleZModCondition_17 ξ)
    (transvectionInProof_6 : SubmoduleZModCondition_13 ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        MatrixSubmoduleCondition_15 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), SubfieldSubMembershipCondition ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → WittVectorSubfieldCarrier p}
    (hE : IsUniformLocal (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * transvectionInProof_3 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.indepFunGt (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → WittVectorSubfieldCarrier p := fun r => (((hu r.1).unit⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) with finitePlaceLog_9
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : OrthonormalCondition (Matrix.diagonal (Sum.elim u g)) :=
    matrixDiagonal fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : OrthonormalCondition (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) :=
      isUnitWittVector (by simp)
  have hElimIdentity_3 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimInProof_52 a i) =
      ξ (Sum.elim E V) 1 (elimInProof_52 a i) := by
    intro i
    have hk := matrixGtProd_2 (b := elimInProof_52 a i) h (hR _) Finset.univ
      (fun β => transvectionInProof_2 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => matrixDiagonal_3 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [elimInProof_52]) _)
    refine (submatrixMatrixEq hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (isUnitWittVector hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [elimInProof_52, hi]
    · rintro (β | β) <;> refine matrixIdentity_459 ?_ <;>
        simp [transvectionInProof_2, Finset.prod_ite_eq, finitePlaceLog_9, Function.Embedding.sumMap]
  have hallImpl : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, elimInProof_52 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, elimInProof_52 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (valueEqZero_436 hsmulImpl _ _ hV hUf).trans (valueEqZero_436 hsmulImpl _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (haddImpl _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (hElimIdentity_3 i) ih).trans
          (haddImpl _ _ _ _ hV h1f).symm)
  have spanUniv_33 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, elimInProof_52 a i =
      frameInProof_41 a + elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [elimInProof_52, frameInProof_41, elimInProof_87, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [elimInProof_52, frameInProof_41, elimInProof_87, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (frameInProof_41 a + elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frameInProof_41 a + elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← spanUniv_33]
    exact (hsmulImpl _ _ _ _ hV hUf).trans ((congrArg _ (hallImpl Finset.univ)).trans
        (hsmulImpl _ _ _ _ hV h1f).symm)
  have prodMulDistribHprod : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameInProof_41 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frameInProof_41 a) ⊞₂ ξ (Sum.elim E V) 1
          (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (haddImpl _ _ _ _ hV hUf).symm.trans (heq.trans (haddImpl _ _ _ _ hV h1f))
  have hX := elimEqMatrix_2 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : WittVectorSubfieldCarrier p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (frameInProof_41 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (frameInProof_41 a)) h1).trans
      ((elimEqMatrix_2 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p), OrthonormalCondition w →
      radius (ξ (Sum.elim E V) w (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * transvectionInProof_3 κ a := by
    intro w hw
    rw [← ZeroSmulMetricSpaceTheory.matrixEqPow]
    refine (transvectionInProof_6 _ _ _ _ hV hw).trans ((elimInProof_88 κ a N _).trans ?_)
    have hLogBound : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        radius (ξ (Sum.elim E V) 1 (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameInProof_41 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [distIdentity_4, prodMulDistribHprod, dist_comm, distIdentity_4]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          radius (ξ (Sum.elim E V) 1 (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          radius (ξ (Sum.elim E V) 1 (elimInProof_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  powBoundInProof_483 _ _
    _ = 4 * transvectionInProof_3 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end SubmoduleZModCondition_5

open SubmoduleZModCondition_5 in
theorem keyInProof : SubmoduleZModCondition_5 := by
  intro hNlt hASImpl hSub fderivInProof_19 lamInProof_84 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex hdescInProof hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hVarArithmeticIdentity⟩ := hASImpl hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      onePointLeCard hdescInProof hAdd hVarArithmeticIdentity (hSub hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT)
    (fderivInProof_19 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT) 
    (fun b M hM Z w hZImpl hw => lamInProof_84 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT M b hM.1 hM.2 Z w hZImpl hw)
    (fun b x y c t hxy hl E' hEImpl => hTS hNlt lamInProof_84 hTU p W n ζ ξ κ hn hp2 hex hdescInProof hT E' b x y c t
        hxy hEImpl hl)
    E a hE (fun β => isUnitInProof_21 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * transvectionInProof_3 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hd2Impl : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hd2Impl] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
