import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition3
import P.ResidueGeometry.FibreBounds.RelIndexIdentity
import P.ResidueGeometry.ModuleRealizations.Matrix3
import P.ResidueGeometry.ModuleRealizations.ExtIff

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.AndCongrRightIffToNatFalseTheory

section truncEntropySum
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def submoduleZMod_81 : Unit × Bool → MixedSampleSpace → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem submoduleZModGt_10 (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ) :
    IsUniformLocal (fun ω x => submoduleZMod_81 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hZImpl.comp (cardEqFintypeCardCardSubtype f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, submoduleZMod_81]

omit [NeZero p] in
theorem matrixInProof_409 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    OrthonormalCondition (matrixInProof_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) := by
  have e : (fun a l => ((matrixInProof_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixInProof_163, matrixInProof_83, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold OrthonormalCondition
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def arithmeticAllDegreesForm_47 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem matrixInProof_136 : OrthonormalCondition (1 : Matrix A A (WittVectorSubfieldCarrier p)) := by
  have e : (fun a l => ((1 : Matrix A A (WittVectorSubfieldCarrier p)) a l).coeff 0) = (1 : Matrix A A (PrimeFieldClosure p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold OrthonormalCondition
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem linearIndependentUniqueIff (z : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixInProof_177 () z) := by
  unfold OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixInProof_177] at this

omit [Fintype A] in
theorem singleIdentity_80 : arithmeticAllDegreesForm_8 α γ j = Pi.single (α, j) 1 + arithmeticAllDegreesForm_47 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_47, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem submoduleZModIdentity_13 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixInProof_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ (submoduleZMod_81 Z α γ) (matrixInProof_177 () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (arithmeticAllDegreesForm_47 γ j) := by
  have hw := matrixInProof_409 h z
  rw [singleIdentity_80, fr.add _ _ _ _ hZImpl hw]
  let hInjectiveIdentity_3 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let rootChainTop : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hConstantCoeffApply_2 : ∀ u, hInjectiveIdentity_3 u = α := fun _ => rfl
  have hMemFilterIdentity_8 : ∀ u, rootChainTop u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixInProof_163 α γ z 1) hInjectiveIdentity_3 (Pi.single (α, j) 1) hZImpl hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixInProof_163 α γ z 1) rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl hw fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have s3Impl := fr.sub Z 1 rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl matrixInProof_136 fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : submoduleZMod_81 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, submoduleZMod_81]
  have pl := fr.pull Z L (matrixInProof_177 () z) (Pi.single ((), j) 1) hZImpl (by
    convert submoduleZModGt_10 hZImpl h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (linearIndependentUniqueIff z)
  rw [← hL] at pl
  rw [s1, s2, s3Impl, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hConstantCoeffApply_2, matrixInProof_163, matrixInProof_83, matrixInProof_177, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hConstantCoeffApply_2, Pi.single_apply]
  · congr 1
    funext u l
    simp [hMemFilterIdentity_8, matrixInProof_163, matrixInProof_83, Matrix.one_apply, h]

omit [Fintype A] in
theorem subMembershipBound_10 (h : α ≠ γ) (m : ℕ) :
    Ultralimits.subMembership (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) (m + 1) ≤
        Ultralimits.subMembership (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  unfold Ultralimits.subMembership
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem wittVectorIdentity_47 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixInProof_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (arithmeticAllDegreesForm_8 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hkerImpl : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hkerImpl
  obtain ⟨χ, hχ⟩ := hkerImpl
  have e : matrixInProof_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p)) =
      (matrixInProof_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p))).updateRow α
      (matrixInProof_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p)) α +
          ((p : WittVectorSubfieldCarrier p) ^ 1 * χ) • matrixInProof_163 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixInProof_163, matrixInProof_83, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : WittVectorSubfieldCarrier p) * χ := by linear_combination (-1 : WittVectorSubfieldCarrier p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixInProof_163, matrixInProof_83, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.mvPolynomialDvdAeval Z _ _ α γ 1 χ h hZImpl (matrixInProof_409 h t) (subMembershipBound_10 h)]

theorem singleIdentity_23 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : IsUniformLocal (fun ω (_ : Unit) => Z a ω) :=
    hZImpl.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have constantCoeffEqAdd := fr.sub Z 1 ia (Pi.single (a, i) 1) hZImpl matrixInProof_136 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hZImpl (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrixInProof_136
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, constantCoeffEqAdd]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def arithmeticAllDegreesForm_57 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := arithmeticAllDegreesForm_8 γ α j

omit [Fintype A] in
theorem valueEqZero_788 (a : A) (hj : (j : ℕ) = 0) : arithmeticAllDegreesForm_47 a j = 0 := by
  funext x
  simp [arithmeticAllDegreesForm_47, hj]

omit [Fintype A] in
theorem singleIdentity_74 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    arithmeticAllDegreesForm_47 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [arithmeticAllDegreesForm_47, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem valueEqZero_726 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hZImpl matrixInProof_136
  rwa [zero_smul, RadialMetricAction.valueEqZero_3] at this

def arithmeticAllDegreesForm_53 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * cardEqT A n κ x y * b y

theorem addIdentity_510 (a a' c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ (a + a') c =
    arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a' c := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem addIdentity_478 (a c c' : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a (c + c') =
    arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a c' := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem valueEqZero_717 (c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ 0 c = 0 := by simp [arithmeticAllDegreesForm_53]

theorem valueEqZero_531 (a : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a 0 = 0 := by simp [arithmeticAllDegreesForm_53]

theorem singleIdentity_100 (x y : A × Fin n) : arithmeticAllDegreesForm_53 κ (Pi.single x 1) (Pi.single y 1) =
    cardEqT A n κ x y := by
  simp only [arithmeticAllDegreesForm_53, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem matrixIdentity_266 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ) :
    conePairing (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) = ((j : ℕ) + 1) * κ ∧
    conePairing (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_57 α γ j)) = (j : ℕ) * κ ∧
    radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← matrixEqPow, fr.gram _ _ _ _ hZImpl matrixInProof_136, fr.gram _ _ _ _ hZImpl matrixInProof_136,
      fr.gram _ _ _ _ hZImpl matrixInProof_136]
  change arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _
  rw [arithmeticAllDegreesForm_57, singleIdentity_80, singleIdentity_80]
  simp only [addIdentity_510, addIdentity_478, singleIdentity_100]
  by_cases hj : (j : ℕ) = 0
  · simp only [valueEqZero_788 _ hj, valueEqZero_717, valueEqZero_531, cardEqT, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [singleIdentity_74 _ hk, singleIdentity_100, cardEqT, hk]
    simp [h, Ne.symm h]
    ring

def matrixInProof_560 (α γ : A) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  fun b l => (1 : Matrix A A (WittVectorSubfieldCarrier p)) (if b then γ else α) l

def simpAllInProof (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem simpAllIdentity (h : α ≠ γ) (b : Bool) : simpAllInProof h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem matrixIdentity_737 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    matrixInProof_190 z (matrixInProof_560 α γ) = (matrixInProof_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))).submatrix
        (simpAllInProof h) id := by
  funext b l
  cases b <;> simp [matrixInProof_190, matrixInProof_163, matrixInProof_83, matrixInProof_560, simpAllIdentity, Matrix.one_apply, h]

omit [NeZero p] in
theorem matrixInProof_297 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixInProof_190 z (matrixInProof_560 α γ)) := by
  rw [matrixIdentity_737 h]
  exact (matrixInProof_409 h z).comp _ (simpAllInProof h).injective

theorem matrixIdentity_616 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixInProof_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
        ξ Z (matrixInProof_190 z (matrixInProof_560 α γ)) (arithmeticAllDegreesForm_4 j) := by
  rw [fr.sub Z _ (simpAllInProof h) _ hZImpl (matrixInProof_409 h z) fun q hq => ?_, matrixIdentity_737 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_4, simpAllIdentity, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [simpAllIdentity, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [simpAllIdentity, e]⟩
    simp [arithmeticAllDegreesForm_8, hα, hγ]

theorem matrixEqMul_33 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (h : α ≠ γ) {a b : PrimeFieldClosure p}
    (hab : a ≠ b) :
    conePairing (ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p a) 1) (arithmeticAllDegreesForm_8 α γ j))
      (ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p b) 1) (arithmeticAllDegreesForm_8 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [matrixIdentity_616 fr hZImpl h, matrixIdentity_616 fr hZImpl h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : OrthonormalCondition (matrixInProof_560 α γ : Matrix Bool A (WittVectorSubfieldCarrier p)) :=
      matrixInProof_136.comp _ (simpAllInProof h).injective
  have P := isUnitNeg p W n ζ ξ κ fr Z (matrixInProof_560 α γ) j ta tb ta hZImpl hw hu
  obtain ⟨G₁, G₂, -⟩ := keyMatrix p W n ζ ξ κ fr Z (matrixInProof_190 ta (matrixInProof_560 α γ)) j hZImpl
      (matrixInProof_297 h ta)
  have box := ZeroSmulMetricSpaceTheory.matrixIdentity_31 (ξ Z (matrixInProof_190 ta (matrixInProof_560 α γ)) (arithmeticAllDegreesForm_4 j))
    (ξ Z (matrixInProof_190 tb (matrixInProof_560 α γ)) (arithmeticAllDegreesForm_4 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem subIdentity_57 (h : α ≠ γ) :
    eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) = κ := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  simp only [Ultralimits.eNNRealLeMetric, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hNeInProof : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hNeInProof]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : SubmoduleZModSubfieldModulesData ζ κ (fun _ : Unit => (j : ℕ)) (submoduleZMod_81 Z α γ))

theorem isHomogeneousEqSide (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (side : Bool) :
    isHomogeneousInProof (b.logLeNatAbs ()) ((b.X ()).ζ (aevalIdentity_2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVec side.toNat))) =
      ξ Z 1 (arithmeticAllDegreesForm_47 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show aevalIdentity_2 (0 : VectorModPow p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).bGt.bot, valueEqZero_788 _ hj,
      valueEqZero_726 fr hZImpl]
    exact FiniteMassSubmoduleSystem.coneEqZero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hknImpl : k < n := by omega
    have hln : ∀ a : VectorModPow p (j : ℕ), aevalIdentity_2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        isHomogeneousMemAlgebraMap a ((⟨k, hknImpl⟩ : Fin n) + 1) := by
      intro a
      simp only [PrimePowerModules.isHomogeneousMemAlgebraMap, aevalIdentity_2]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, singleIdentity_74 _ hk]
    cases side
    · have e := b.zMod_27 () 0 ⟨k, hknImpl⟩ (by simp; omega)
      simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact singleIdentity_23 fr hZImpl α _
    · have e := b.pairInProof () ⟨k, hknImpl⟩ (by simp; omega)
      refine e.trans ?_
      exact singleIdentity_23 fr hZImpl γ _

theorem isHomogeneousIdentity_5 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) :
    isHomogeneousInProof (b.logLeNatAbs ()) ((b.X ()).ζ (aevalIdentity_2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVec 1))) =
        ξ Z 1 (arithmeticAllDegreesForm_47 γ j) :=
  isHomogeneousEqSide b fr hZImpl true

theorem isHomogeneousEqSingle (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) :
    isHomogeneousInProof (b.logLeNatAbs ()) ((b.X ()).ζ (aevalIdentity_2 (basisVec 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zMod_27 () 0 j le_rfl
  simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : aevalIdentity_2 (basisVec 0 : VectorModPow p (j : ℕ)) = PrimePowerModules.isHomogeneousMemAlgebraMap (basisVec 0) ((j : ℕ) + 1) := by
    simp [PrimePowerModules.isHomogeneousMemAlgebraMap, aevalIdentity_2]
  rw [hln]
  exact e.trans (singleIdentity_23 fr hZImpl α j)

theorem isHomogeneousIdentity_6 (fr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) :
    isHomogeneousInProof (b.logLeNatAbs ()) ((b.X ()).ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ (b.X ()).ζ
        (aevalIdentity_2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVec 0))) =
      ξ Z 1 (arithmeticAllDegreesForm_57 α γ j) := by
  rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity]
  have e := b.pairInProof () j le_rfl
  have hln : aevalIdentity_2 (basisVec 1 : VectorModPow p (j : ℕ)) = PrimePowerModules.isHomogeneousMemAlgebraMap (basisVec 1) ((j : ℕ) + 1) := by
    simp [PrimePowerModules.isHomogeneousMemAlgebraMap, aevalIdentity_2]
  rw [hln, e, show ζ (fun _ : Unit => submoduleZMod_81 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from singleIdentity_23 fr hZImpl γ j]
  have low := isHomogeneousEqSide b fr hZImpl false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [isHomogeneousInProof] at low
  rw [low, arithmeticAllDegreesForm_57, singleIdentity_80, fr.add _ _ _ _ hZImpl matrixInProof_136]
end truncEntropySum
end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.AndCongrRightIffToNatFalseTheory
