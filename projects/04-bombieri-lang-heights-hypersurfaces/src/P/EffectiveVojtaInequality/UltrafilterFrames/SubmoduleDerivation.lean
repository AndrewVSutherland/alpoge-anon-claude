module
public import P.EffectiveFunctionFields.PlaceDeterminants.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def toFunMapAdd_46 (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem mulIdentity_1176 [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem finrankLtCard [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def isLocalRingMaximalIdeal {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu hvImpl := ⟨H.add_mem hu.1 hvImpl.1, fun x hx => by simp [hu.2 x hx, hvImpl.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem xMemIdeal {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ isLocalRingMaximalIdeal H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem hBoundInProof_7 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    isLocalRingMaximalIdeal H B ≤ H := fun _ hu => hu.1

theorem submoduleEqP {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem mulEqAdd_166 (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem aevalIdentity_452 (f g : ι → K) (v h : Derivation ℚ K K) :
    aevalInProof_2 f g ⁅v, h⁆ = v (aevalInProof_2 f g h) - h (aevalInProof_2 f g v) + submoduleDerivation f g v h := by
  simp only [aevalInProof_2, submoduleDerivation]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mulEqAdd_166 (f i) (g i) v h

def derivationInProof_125 (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def derivationInProof_18 (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def derivationInProof_26 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := toFunMapAdd_46 g ∘ₗ derivationInProof_125 f

theorem derivationEqAeval_4 (f g : ι → K) (v : Derivation ℚ K K) : derivationInProof_26 f g v = aevalInProof_2 f g v := rfl

def derivationInProof_28 (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (submoduleDerivation f g)
    (fun v w h => by
      simp only [submoduleDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [submoduleDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem derivationEqSubmoduleDerivation (f g : ι → K) (v h : Derivation ℚ K K) :
    derivationInProof_28 f g v h = submoduleDerivation f g v h := rfl

theorem derivationIdentity_42 (f g : ι → K) (v h : Derivation ℚ K K) : derivationInProof_28 f g h v = -derivationInProof_28 f g v h := by
  simp only [derivationEqSubmoduleDerivation, submoduleDerivation, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def submoduleDerivation_4 (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (derivationInProof_26 f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem submoduleDerivationIffAeval {x : Derivation ℚ K K} : x ∈ submoduleDerivation_4 W f g ↔ x ∈ W ∧ aevalInProof_2 f g x = 0 := by
  simp [submoduleDerivation_4, Submodule.mem_inf, LinearMap.mem_ker, derivationEqAeval_4]

theorem aevalEqDerivation_6 (bracket : CharZeroDerivationCondition_3) {x y : Derivation ℚ K K} (hx : x ∈ submoduleDerivation_4 W f g)
    (hy : y ∈ submoduleDerivation_4 W f g) : aevalInProof_2 f g ⁅x, y⁆ = derivationInProof_28 f g x y :=
  bracket K ι f g x y (submoduleDerivationIffAeval.1 hx).2 (submoduleDerivationIffAeval.1 hy).2

theorem submoduleDerivationMembership (bracket : CharZeroDerivationCondition_3) (hW : ArithmeticCondition_18 W) {x y : Derivation ℚ K K}
    (hx : x ∈ submoduleDerivation_4 W f g) (hy : y ∈ submoduleDerivation_4 W f g) (hxy : derivationInProof_28 f g x y = 0) :
    ⁅x, y⁆ ∈ submoduleDerivation_4 W f g :=
  submoduleDerivationIffAeval.2 ⟨hW x (submoduleDerivationIffAeval.1 hx).1 y (submoduleDerivationIffAeval.1 hy).1,
    by rw [aevalEqDerivation_6 bracket hx hy, hxy]⟩

theorem submoduleDerivationDerivation (bracket : CharZeroDerivationCondition_3) (hW : ArithmeticCondition_18 W) :
    ArithmeticCondition_18 (isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)) := by
  intro u hu x hx
  rw [xMemIdeal] at hu hx ⊢
  have tendstoAtTop_26 := submoduleDerivationMembership bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨tendstoAtTop_26, fun y hy => ?_⟩
  have hxy := submoduleDerivationMembership bracket hW hx.1 hy (hx.2 y hy)
  have huy := submoduleDerivationMembership bracket hW hu.1 hy (hu.2 y hy)
  rw [← aevalEqDerivation_6 bracket tendstoAtTop_26 hy, lie_lie, ← derivationEqAeval_4, map_sub, derivationEqAeval_4,
    derivationEqAeval_4, aevalEqDerivation_6 bracket hu.1 hxy, aevalEqDerivation_6 bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem valueEqZero_1123 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, hvW, hvImpl⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have hvH : v ∈ submoduleDerivation_4 W f g := submoduleDerivationIffAeval.2 ⟨hvW, by
    simp only [aevalInProof_2, hvImpl, mulIdentity_1176, hi₀, mul_one, sub_self]⟩
  have h := (xMemIdeal.1 hu).2 v hvH
  rw [derivationEqSubmoduleDerivation, submoduleDerivation] at h
  simp only [hdu, hvImpl, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, mulIdentity_1176, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem finiteDimensionalLtCard {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)) ∧
      finrank K (isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)) < Fintype.card ι := by
  classical
  let R := isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)
  let S := LinearMap.ker (toFunMapAdd_46 g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (derivationInProof_125 f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (submoduleDerivationIffAeval.1 (xMemIdeal.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationInProof_125 f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (submoduleDerivationIffAeval.1 (xMemIdeal.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, valueEqZero_1123 hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (finrankLtCard i₀ (by simp [toFunMapAdd_46, Pi.single_apply, hi₀]))⟩

theorem finiteDimensionalLeCard_4 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ submoduleDerivation_4 W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (toFunMapAdd_46 g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (derivationInProof_125 f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (submoduleDerivationIffAeval.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (derivationInProof_18 g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [derivationInProof_18, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationInProof_125 f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : derivationInProof_18 g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (submoduleDerivationIffAeval.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := finrankLtCard (φ := toFunMapAdd_46 g) i₀ (by simp [toFunMapAdd_46, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := finrankLtCard (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem matrixNeZero_4 (bracket : CharZeroDerivationCondition_3) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ submoduleDerivation_4 W f g)
    (hdisj : Disjoint (isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g)) C)
    (hsup : submoduleDerivation_4 W f g ≤ isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (hspanImpl : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => aevalInProof_2 f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => hspanImpl ▸ Submodule.subset_span (Set.mem_range_self a)
  intro hdetImpl
  obtain ⟨z, hz, hzMImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetImpl
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', derivationInProof_28 f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * aevalInProof_2 f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hzMImpl a'
    calc derivationInProof_28 f g (∑ a, z a • h a) (h a') = ∑ a, z a * derivationInProof_28 f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * aevalInProof_2 f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [aevalEqDerivation_6 bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have hLinearMapIdentity_12 : C ≤ LinearMap.ker (derivationInProof_28 f g (∑ a, z a • h a)) :=
    hspanImpl ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ isLocalRingMaximalIdeal (submoduleDerivation_4 W f g) (derivationInProof_28 f g) := by
    refine xMemIdeal.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, derivationIdentity_42 f g r, (xMemIdeal.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (hLinearMapIdentity_12 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.System

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.System

theorem aevalIdentityMapZero : CharZeroDerivationCondition_3 := by
  intro K ι _ _ _ f g v h hvImpl hh
  rw [aevalIdentity_452, hvImpl, hh, map_zero, map_zero, sub_zero, zero_add]

theorem bracketHsurj : ArithmeticCondition_165 := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨hFinitePlaceIdentity_4, hHsurj⟩ := finiteDimensionalLtCard hi₀ hsurj hinj
  set H := submoduleDerivation_4 W f g
  set R := isLocalRingMaximalIdeal H (derivationInProof_28 f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have hCLeH_2 : C ≤ H := Submodule.map_subtype_le H q
  have nhdsInProof : R ≤ H := hBoundInProof_7 H _
  have hHW : H ≤ W := fun x hx => (submoduleDerivationIffAeval.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, hyqImpl, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR hyqImpl
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨connectedComponentInInProof_3, hBracket_2⟩ := finiteDimensionalLeCard_4 hi₀ hinj hCLeH_2
  obtain ⟨e, heW, he⟩ := hsurj (Pi.single i₀ 1)
  have hScIdentity_10 : aevalInProof_2 f g e = 1 := by
    simp only [aevalInProof_2, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [aevalInProof_2] at hScIdentity_10
  let hAckBound := Module.finBasis K R
  let boundedDegreeMvPolynomial_6 := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => hAckBound a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => boundedDegreeMvPolynomial_6 a
  have hu : Submodule.span K (Set.range u) = R := submoduleEqP hAckBound
  have hw : Submodule.span K (Set.range w) = C := submoduleEqP boundedDegreeMvPolynomial_6
  have hFinrankEqMemRange : ∀ a, u a ∈ R := fun a => (hAckBound a).2
  have hmemC : ∀ a, w a ∈ C := fun a => (boundedDegreeMvPolynomial_6 a).2
  have hmemH : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [nhdsInProof (hFinrankEqMemRange a), hCLeH_2 (hmemC a)]
  have hLinearIndependentIdentity_18 : LinearIndependent K u := hAckBound.linearIndependent.map' R.subtype R.ker_subtype
  have hLinearIndependentIdentity_10 : LinearIndependent K w := boundedDegreeMvPolynomial_6.linearIndependent.map' C.subtype C.ker_subtype
  have hSubmoduleIdentity_105 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have hDisjointEqBy_6 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (submoduleDerivationIffAeval.1 (sup_le nhdsInProof hCLeH_2 hx)).2
    rw [← derivationEqAeval_4, map_smul, derivationEqAeval_4, hScIdentity_10, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, hHsurj, hBracket_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hLinearIndependentIdentity_18.sum_type hLinearIndependentIdentity_10 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [hSubmoduleIdentity_105, Set.range_const]
    exact hDisjointEqBy_6
  · rw [Set.Sum.elim_range, Submodule.span_union, hSubmoduleIdentity_105, Set.range_const]
    refine le_antisymm (sup_le (sup_le (nhdsInProof.trans hHW) (hCLeH_2.trans hHW))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 heW))) fun x hx => ?_
    have hxH : x - aevalInProof_2 f g x • e ∈ H := submoduleDerivationIffAeval.2 ⟨W.sub_mem hx (W.smul_mem _ heW), by
      rw [← derivationEqAeval_4, map_sub, map_smul, derivationEqAeval_4, derivationEqAeval_4, hScIdentity_10, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨aevalInProof_2 f g x, rfl⟩ : aevalInProof_2 f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show ArithmeticCondition_18 (Submodule.span K (Set.range u))
    rw [hu]
    exact submoduleDerivationDerivation bracket hW
  · intro x
    exact (submoduleDerivationIffAeval.1 (hmemH x)).2
  · show aevalInProof_2 f g e ≠ 0
    rw [hScIdentity_10]
    exact one_ne_zero
  · intro a x
    exact (aevalEqDerivation_6 bracket (nhdsInProof (hFinrankEqMemRange a)) (hmemH x)).trans ((xMemIdeal.1 (hFinrankEqMemRange a)).2 _ (hmemH x))
  · exact matrixNeZero_4 bracket hCLeH_2 hdisj hsup hLinearIndependentIdentity_10 hw

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
