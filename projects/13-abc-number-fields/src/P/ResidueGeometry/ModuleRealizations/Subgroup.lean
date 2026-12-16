import P.ResidueGeometry.ModuleRealizations.LamZModCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (VectorModPow stableGLModPow basisVec)

theorem namesEmbedding : PrimeNeZeroCondition_11 := by
  intro p _ _ m A _ _ Z hZImpl
  have names : ResidueGeometry.IsUniformLocal fun ω k =>
      isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m) ω :=
    ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt (Function.Embedding.refl ℕ) (1 : stableGLModPow p m) (matrixInProof_57 A)
  obtain ⟨g, hg⟩ := ResidueGeometry.conj' names.1 hZImpl.1
      (ResidueGeometry.ExportDependsOnTheory.bothInProof names hZImpl)
  have ex : ∃ g : subgroupEquiv, ∀ k, moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ)
      (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold actInProof_4
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework.ResidueGeometry (stableGL IsUniformLocal MixedSampleSpace stableGLModPow basisVec VectorModPow)

namespace PrimeSubmoduleCondition_3

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def isoLin (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem isoLinEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    isoLin a f x = x + ∑ k, f k x • a k := by
  simp [isoLin]

theorem isoLinIdentity {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : isoLin a f (isoLin b f x) = isoLin (a + b) f x := by
  simp only [isoLinEqSum, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem isoLinEqX (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : isoLin 0 f x = x := by
  simp [isoLinEqSum]

def mvPolynomialDvdAeval (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (isoLin a f) (isoLin (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinIdentity (fun j k => by simp [h]), add_neg_cancel,
          isoLinEqX]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinIdentity h, neg_add_cancel, isoLinEqX]; rfl)

def subgroupInProof_66 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : stableGL R :=
  ⟨mvPolynomialDvdAeval a f h, hf.mono fun n hn => by simp [mvPolynomialDvdAeval, isoLinEqSum, hn]⟩

theorem subgroupEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (subgroupInProof_66 a f h hf).1 x = x + ∑ k, f k x • a k :=
  isoLinEqSum a f x

theorem subgroupIdentity_4 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (subgroupInProof_66 a f h hf).1 x 0 = x 0 := by
  rw [subgroupEqSum]
  simp [ha]

theorem finsuppIdentity [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0Impl : ∀ k, v k 0 = 0)
    (finsuppSingle_54 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (finsuppSingle_55 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : stableGL R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [finsuppSingle_55]
  let E₁ := subgroupInProof_66 v f h1 hf1
  let E₂ := subgroupInProof_66 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, subgroupIdentity_4 _ _ _ _ (fun k => by simp [hc0 k]),
      subgroupIdentity_4 _ _ _ _ hv0Impl]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, finsuppSingle_54, hc0]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, Finsupp.single_apply, hc.eq_iff, finsuppSingle_55, hd]

theorem cIdentity_10 {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNeInProof ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [ArithmeticProofFramework.ResidueGeometry.eventProbability, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem matrixPos_7 (A : Type) [Fintype A] (k : A) : 0 < matrixInProof_57 A k ∧ matrixInProof_57 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem subgroupZModIff_3 {p m : ℕ} (x : VectorModPow p m) : x ∈ ArithmeticProofFramework.PrimePowerModules.hyp (1 : stableGLModPow p m) 0 ↔ x 0 = 0 := by
  have : ArithmeticProofFramework.PrimePowerModules.hyp (1 : stableGLModPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hAlgebraMapNeZero => hl (hAlgebraMapNeZero ▸ h0)⟩

end PrimeSubmoduleCondition_3

theorem zModCIdentity : PrimeSubmoduleCondition_3 := by
  intro p _ m A A' _ _ _ _ Z L _ hLogDerivIdealSheafIterateLePow
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := PrimeSubmoduleCondition_3.cIdentity_10 hLogDerivIdealSheafIterateLePow (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => matrixInProof_57 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (matrixInProof_57 A).injective (by simpa [c] using h)
  have hA := PrimeSubmoduleCondition_3.matrixPos_7 A
  have hA' := PrimeSubmoduleCondition_3.matrixPos_7 A'
  have hCNotMemAdjoin : ∀ j k, matrixInProof_57 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hMatrixNeHA : ∀ β k, matrixInProof_57 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := PrimeSubmoduleCondition_3.finsuppIdentity (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (matrixInProof_57 A k) 1) (fun j => Finsupp.lapply (matrixInProof_57 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hCNotMemAdjoin j k])
        (fun j k => by simp [Ne.symm (hCNotMemAdjoin j k)])
    (fun j k => by simp [Finsupp.single_apply, (matrixInProof_57 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (matrixInProof_57 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (matrixInProof_57 A' β)
  have hvImpl : ∀ k l, (∀ β, matrixInProof_57 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (matrixInProof_57 A' β) := fun j x => by simp [ψ]
  have submoduleZMod_125 : ∀ k β, v k (matrixInProof_57 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (matrixInProof_57 A').injective.eq_iff]
  have hMatrixNeHA_2 : ∀ β, matrixInProof_57 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0Impl, hTe, hT⟩ := PrimeSubmoduleCondition_3.finsuppIdentity v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hvImpl k 0 hMatrixNeHA_2)
    (fun j => by simp [hψ, hMatrixNeHA_2])
    (fun j k => hvImpl j _ fun β => hMatrixNeHA β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hMatrixNeHA β k)])
    (fun j k => by
      rw [hψ]
      simp only [submoduleZMod_125, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ matrixInProof_57 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have isIntegralInProof_185 : ∀ k, S.1.symm (Finsupp.single (matrixInProof_57 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hInvNonnegIdentity : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0Impl, hInvNonnegIdentity]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [ArithmeticProofFramework.PrimePowerModules.valuationStrictBound, Submodule.mem_map, PrimeSubmoduleCondition_3.subgroupZModIff_3]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [isIntegralInProof_185, hT]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace SubmoduleZModCondition_16

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem shiftElimEq {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMatrixCondition h₁).2
  have sub' := (S.coneMatrixCondition h₂).2
  exact (distIdentity_2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem addBound_27 (hγ : IsWindowRangeWeight p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b))
    (s' : IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n a') (S.aevalNeIdeal γ n b')) :
    IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n (a + a')) (S.aevalNeIdeal γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDenseHjTheory.addGt_4 hE κ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) => S.coneInProof_12 hγ hE
  rw [S.addIdentity_119 hγ h₃, S.addIdentity_119 hγ h₁, S.addIdentity_119 hγ h₂,
      shiftElimEq S hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shiftElimEq S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem submoduleZMod_87 (hγ : IsWindowRangeWeight p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, subMembership a (k + i) ≤ subMembership b k) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b) := by
  have single : ∀ (j : Fin n) t E, IsUniformLocal E →
      S.aevalNeIdeal γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.addIdentity_106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDenseHjTheory.sizeStrongInductionOn (ι := Unit) i
    (P := fun A B => IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.aevalNeIdeal γ n fun k => A ((), k))
      (S.aevalNeIdeal γ n fun k => B ((), k)))
    (fun A B A' B' s s' => addBound_27 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.valueEqZero_95 γ _).trans (S.valueEqZero_95 γ _).symm)
  · have gen := (S.submoduleZMod_25 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.valueEqZero_21 hγ hE]
    exact (S.valueEqZero_95 γ E).trans (RadialMetricAction.valueEqZero_10 t).symm
  · exact ((S.submoduleZMod_25 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem spanIdentity_52 (hγ : IsWindowRangeWeight p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) ⊞₂ S.aevalNeIdeal γ n (fun j => a (β, j))
        (E β)) ⊞₂
      boxSum ((Finset.univ.erase α).erase β) fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.matrixEqZero_5 hE
  flat.spanIdentity_6 (u := fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.coneInProof_12 hγ ((iffCardSubmoduleIndep.1 hE).1 δ) _)

end SubmoduleZModCondition_16

theorem lamMeasurableSet : SubmoduleZModCondition_16 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := filterGam (p := p) hU.measurableSet hI
  have valuationEqOne_6 : IsUniformLocal fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using IsDenseHjTheory.updateGt_2 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [SubmoduleZModCondition_16.spanIdentity_52 S hγ valuationEqOne_6 e, SubmoduleZModCondition_16.spanIdentity_52 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, SubmoduleZModCondition_16.submoduleZMod_87 S hγ i χ hl _ _ (IsDenseHjTheory.coordGt_2 hE e)]
  refine congrArg _ (spanIdentity fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules

namespace LamSubmoduleCondition_7

variable {p : ℕ} [Fact p.Prime]

theorem sumIdentity_66 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) :
    finsuppSingle_7 r l = ∑ k, if matrixInProof_57 A k = l then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  rw [sumIdentity_66]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : matrixInProof_57 A k ≠ 0 := by simp [matrixInProof_57]
  simp [this]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) =
    r k := by
  rw [sumIdentity_66, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(matrixInProof_57 A).injective.ne hb]
  · simp

theorem realZMODCondition_7 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittVectorSubfieldCarrier p)
    (h : ∀ k, (p : WittVectorSubfieldCarrier p) ^ n ∣ r k - r' k) : (finsuppSingle_7 r).RealZMODCondition n (finsuppSingle_7 r') := by
  intro l
  rw [sumIdentity_66, sumIdentity_66, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  have hNeInProof : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNeInProof
  exact ⟨matrixInProof_57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmoduleCondition_7

open LamSubmoduleCondition_7 in
theorem lamLine : LamSubmoduleCondition_7 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLogBound_36 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSingle_7 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (valueEqZero_184 _) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega)
      (realZMODCondition_7 _ _ _ (hc α))
  unfold actSpan
  simp only [hLogBound_36]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_3

variable {p : ℕ} [Fact p.Prime]

theorem locIdentity_4 {Γ : Type} (a b : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) :=
  rfl

theorem vIdentity_24 {m : ℕ} (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial (1 : stableGLModPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumMvPolynomial
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvPolynomialInProof_30, basisVec, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, matrixInProof_57]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) =
    r k := by
  simp only [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((matrixInProof_57 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem lIdentity_9 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ)
    (h : finsuppSingle_7 r l ≠ 0) :
    ∃ k, matrixInProof_57 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  have hNeInProof : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  exact ⟨matrixInProof_57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmoduleCondition_3

open LamSubmoduleCondition_3 in
theorem lamHZ_2 : LamSubmoduleCondition_3 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZImpl hw
  have hZ' : IsUniformLocal (fun ω α => moveVar g (fun ω α => Z α ω) ω α) := hZImpl.locInProof g
  have line : ∀ α (j : Fin (m + 1)), (g * actInProof_4 m Z) • isHomogeneousInProof R.hφ
      (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) =
      actInProof_4 m (fun α => moveVar g (Z α)) • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (actInProof_4 m fun α => moveVar g (Z α)) (g * actInProof_4 m Z) 1
        (finsuppSingle_7 (w α))
      ((j : ℕ) + 1) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega) rfl (nIdentity_2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := lIdentity_9 _ l hl
        rw [locIdentity_4, hC p m Z hZImpl k]
        exact (hC p m (fun α => moveVar g (Z α)) hZ' k).symm)
    rwa [vIdentity_24] at key
  unfold actSpan
  rw [smul_smul, ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  congr 1
  funext α
  rw [ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  congr 1
  funext j
  rw [smul_comm (g * actInProof_4 m Z), smul_comm (actInProof_4 m _), line α j]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
