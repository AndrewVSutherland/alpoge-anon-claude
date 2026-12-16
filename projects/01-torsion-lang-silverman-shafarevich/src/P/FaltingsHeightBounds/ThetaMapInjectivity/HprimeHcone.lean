module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

section IsOpenValuationConditionCondition

variable {ι L K : Type*} [Field L] [Field K]

private def mvPolynomialInProof_91 (f : K →+ L) (q : MvPolynomial ι K) : MvPolynomial ι L :=
  ∑ m ∈ q.support, monomial m (f (q.coeff m))

private theorem mvPolynomialEqCoeff_4 (f : K →+ L) (q : MvPolynomial ι K) (n : ι →₀ ℕ) :
    (mvPolynomialInProof_91 f q).coeff n = f (q.coeff n) := by
  classical
  simp only [mvPolynomialInProof_91, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

private def ArithmeticAbelianHeightsCondition_452 (i : L →+* K) (f : K →+ L) : Prop :=
  ∀ c z, f (i c * z) = c * f z

private theorem ArithmeticAbelianHeightsCondition_452.matrixGt_30 {i : L →+* K} {f : K →+ L} (hf : ArithmeticAbelianHeightsCondition_452 i f)
    (w : K) : ArithmeticAbelianHeightsCondition_452 i (f.comp (AddMonoidHom.mulLeft w)) := by
  intro c z
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
  rw [mul_left_comm, hf]

private theorem mvPolynomialIdentity_126 (f : K →+ L) (q r : MvPolynomial ι K) :
    mvPolynomialInProof_91 f (q + r) = mvPolynomialInProof_91 f q + mvPolynomialInProof_91 f r := by
  ext n
  simp [mvPolynomialEqCoeff_4]

private theorem mvPolynomialEqZero_130 (f : K →+ L) : mvPolynomialInProof_91 f (0 : MvPolynomial ι K) = 0 := by
  ext n
  simp [mvPolynomialEqCoeff_4]

private theorem mvPolynomialIdentity_518 (f : K →+ L) (w : K) (q : MvPolynomial ι K) :
    mvPolynomialInProof_91 f (C w * q) = mvPolynomialInProof_91 (f.comp (AddMonoidHom.mulLeft w)) q := by
  ext n
  simp only [mvPolynomialEqCoeff_4, coeff_C_mul, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulLeft]

private theorem mvPolynomialIdentity_448 (f : K →+ L) (j : ι) (q : MvPolynomial ι K) :
    mvPolynomialInProof_91 f (X j * q) = X j * mvPolynomialInProof_91 f q := by
  classical
  ext n
  rw [mvPolynomialEqCoeff_4, coeff_X_mul', coeff_X_mul']
  split_ifs
  · rw [mvPolynomialEqCoeff_4]
  · rw [map_zero]

private theorem mvPolynomialEqMul_17 {i : L →+* K} {f : K →+ L} (hf : ArithmeticAbelianHeightsCondition_452 i f)
    (p : MvPolynomial ι L) : mvPolynomialInProof_91 f (map i p) = C (f 1) * p := by
  ext n
  rw [mvPolynomialEqCoeff_4, coeff_map, coeff_C_mul, ← mul_one (i (p.coeff n)), hf, mul_comm]

private theorem mvPolynomialEqMul_28 {i : L →+* K} {f : K →+ L} (hf : ArithmeticAbelianHeightsCondition_452 i f)
    (a b : MvPolynomial ι L) (α : K) :
    mvPolynomialInProof_91 f (map i a - C α * map i b) = C (f 1) * a - C (f α) * b := by
  ext n
  rw [mvPolynomialEqCoeff_4, coeff_sub, coeff_C_mul, coeff_map, coeff_map, map_sub, coeff_sub,
    coeff_C_mul, coeff_C_mul, ← mul_one (i (a.coeff n)), hf, mul_comm α, hf]
  ring

private def MvPolynomialCondition_37 (i : L →+* K) (P : Ideal (MvPolynomial ι L)) (q : MvPolynomial ι K) :
    Prop :=
  ∀ f : K →+ L, ArithmeticAbelianHeightsCondition_452 i f → mvPolynomialInProof_91 f q ∈ P

private def idealMvPolynomial_72 (i : L →+* K) (P : Ideal (MvPolynomial ι L)) :
    Ideal (MvPolynomial ι K) where
  carrier := {q | MvPolynomialCondition_37 i P q}
  add_mem' := fun {q r} hq hr f hf => by
    rw [mvPolynomialIdentity_126]
    exact P.add_mem (hq f hf) (hr f hf)
  zero_mem' := fun f _ => by
    rw [mvPolynomialEqZero_130]
    exact P.zero_mem
  smul_mem' := fun r q hq => by
    change MvPolynomialCondition_37 i P (r * q)
    induction r using MvPolynomial.induction_on with
    | C w =>
      intro f hf
      rw [mvPolynomialIdentity_518]
      exact hq _ (hf.matrixGt_30 w)
    | add r s hr hs =>
      intro f hf
      rw [add_mul, mvPolynomialIdentity_126]
      exact P.add_mem (hr f hf) (hs f hf)
    | mul_X r j hr =>
      intro f hf
      rw [mul_comm r, mul_assoc, mvPolynomialIdentity_448]
      exact P.mul_mem_left _ (hr f hf)

private theorem iffIff_23 {i : L →+* K} {P : Ideal (MvPolynomial ι L)}
    {q : MvPolynomial ι K} : q ∈ idealMvPolynomial_72 i P ↔ MvPolynomialCondition_37 i P q :=
  Iff.rfl

private theorem idealBound_45 (i : L →+* K) (P : Ideal (MvPolynomial ι L)) :
    Ideal.map (MvPolynomial.map i) P ≤ idealMvPolynomial_72 i P := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, iffIff_23]
  intro f hf
  rw [mvPolynomialEqMul_17 hf]
  exact P.mul_mem_left _ hp

private theorem valueNeZero_472 (i : L →+* K) :
    ∃ f : K →+ L, ArithmeticAbelianHeightsCondition_452 i f ∧ f 1 ≠ 0 := by
  let _ : Algebra L K := i.toAlgebra
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L K, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L (1 : K)).mp h)
  refine ⟨φ.toAddMonoidHom, fun c z => ?_, hφ⟩
  have h : i c * z = c • z := (Algebra.smul_def c z).symm
  change φ (i c * z) = c * φ z
  rw [h, map_smul, smul_eq_mul]

private theorem existsToAlgebraSubmodule (i : L →+* K) {v : K} (hvImpl : v ∉ Set.range i) :
    ∃ f : K →+ L, ArithmeticAbelianHeightsCondition_452 i f ∧ f 1 = 0 ∧ f v ≠ 0 := by
  let _ : Algebra L K := i.toAlgebra
  let W : Submodule L K := Submodule.span L {1}
  have hvW : W.mkQ v ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    refine hvImpl ⟨c, ?_⟩
    rw [← hc, Algebra.smul_def, mul_one]
    rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L (K ⧸ W), φ (W.mkQ v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hvW ((Module.forall_dual_apply_eq_zero_iff L _).mp h)
  refine ⟨(φ ∘ₗ W.mkQ).toAddMonoidHom, fun c z => ?_, ?_, hφ⟩
  · have h : i c * z = c • z := (Algebra.smul_def c z).symm
    change (φ ∘ₗ W.mkQ) (i c * z) = c * (φ ∘ₗ W.mkQ) z
    rw [h, map_smul, smul_eq_mul]
  · change φ (W.mkQ 1) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span rfl),
      map_zero]

private theorem bMemP {P : Ideal (MvPolynomial ι L)} {c : L} (hc : c ≠ 0)
    {b : MvPolynomial ι L} (h : C c * b ∈ P) : b ∈ P := by
  have h' := P.mul_mem_left (C c⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h'

private theorem hMemP (i : L →+* K) {P : Ideal (MvPolynomial ι L)}
    {h : MvPolynomial ι L} (hh : map i h ∈ idealMvPolynomial_72 i P) : h ∈ P := by
  obtain ⟨f, hf, hf1⟩ := valueNeZero_472 i
  have h' := iffIff_23.mp hh f hf
  rw [mvPolynomialEqMul_17 hf] at h'
  exact bMemP hf1 h'

private theorem mulMemP_3 (i : L →+* K) {P : Ideal (MvPolynomial ι L)}
    {a b : MvPolynomial ι L} {α : K} (hab : map i a - C α * map i b ∈ idealMvPolynomial_72 i P)
    (hb : b ∉ P) : ∃ c : L, a - C c * b ∈ P := by
  by_cases hα : α ∈ Set.range i
  · obtain ⟨c, rfl⟩ := hα
    refine ⟨c, hMemP i ?_⟩
    rwa [map_sub, map_mul, map_C]
  · obtain ⟨f, hf, hf1, hfα⟩ := existsToAlgebraSubmodule i hα
    have h := iffIff_23.mp hab f hf
    rw [mvPolynomialEqMul_28 hf, hf1, C_0, zero_mul, zero_sub, P.neg_mem_iff] at h
    exact absurd (bMemP hfα h) hb

end IsOpenValuationConditionCondition

section Roots

variable {ι L : Type*} [Field L]

private def aevalIdentity_19 (p : Polynomial L) (a b : MvPolynomial ι L) : MvPolynomial ι L :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * a ^ j * b ^ (p.natDegree - j)

private theorem mvPolynomialIdentity_162 {R : Type*} [CommRing R] (φ : MvPolynomial ι L →+* R)
    (p : Polynomial L) (a b : MvPolynomial ι L) (x : R) (hx : φ a = x * φ b) :
    φ (aevalIdentity_19 p a b) = φ b ^ p.natDegree * p.eval₂ (φ.comp C) x := by
  rw [aevalIdentity_19, map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, hx, RingHom.comp_apply, mul_pow,
    ← pow_mul_pow_sub (φ b) hj']
  ring

private theorem xIdentity_156 {E : Type*} [Field E] (e : ℂ →+* E)
    {q : Polynomial ℂ} (hq : q ≠ 0) {x : E} (hx : q.eval₂ e x = 0) : ∃ α : ℂ, x = e α := by
  have h := congrArg (Polynomial.eval₂ e x)
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q)))
  rw [hx, ← Polynomial.coe_eval₂RingHom, map_mul, map_multiset_prod, Multiset.map_map] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_eq_zero,
      Polynomial.leadingCoeff_eq_zero] at h0
    exact absurd h0 hq
  · obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
    simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hy
    exact ⟨y, hy⟩

private theorem algebraMapIdentity_227 {F : Type*} [Field F] [Algebra L F]
    (i : L →+* ℂ) (ρ : MvPolynomial ι L →ₐ[L] F) (Q : Ideal (MvPolynomial ι ℂ)) (hQ : Q.IsPrime)
    (hle : ∀ p ∈ RingHom.ker ρ, map i p ∈ Q) (hgeImpl : Q ≤ Ideal.map (map i) (RingHom.ker ρ))
    (a b : MvPolynomial ι L) (hb : ρ b ≠ 0) (hk : IsAlgebraic L (ρ a / ρ b)) :
    ∃ c : L, ρ a / ρ b = algebraMap L F c := by
  obtain ⟨p, hp0, hpk⟩ := hk
  have hBNotMemRoots : b ∉ RingHom.ker ρ := fun h => hb (RingHom.mem_ker.mp h)
  have hH : aevalIdentity_19 p a b ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker]
    have h := mvPolynomialIdentity_162 ρ.toRingHom p a b (ρ a / ρ b) (div_mul_cancel₀ _ hb).symm
    have hC : ρ.toRingHom.comp C = algebraMap L F := by
      ext c
      have := ρ.commutes c
      rw [MvPolynomial.algebraMap_eq] at this
      exact this
    rw [hC, ← Polynomial.aeval_def, hpk, mul_zero] at h
    exact h
  let ψ : MvPolynomial ι ℂ →+* FractionRing (MvPolynomial ι ℂ ⧸ Q) :=
    (algebraMap (MvPolynomial ι ℂ ⧸ Q) (FractionRing (MvPolynomial ι ℂ ⧸ Q))).comp
      (Ideal.Quotient.mk Q)
  have hψ : ∀ q, ψ q = 0 ↔ q ∈ Q := fun q => by
    change algebraMap _ _ (Ideal.Quotient.mk Q q) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hb' : ψ (map i b) ≠ 0 := fun h =>
    hBNotMemRoots (hMemP i (idealBound_45 i _ (hgeImpl ((hψ _).mp h))))
  set κ := ψ (map i a) / ψ (map i b) with hκ
  have oneLeExpExp : p.eval₂ ((ψ.comp C).comp i) κ = 0 := by
    have h := mvPolynomialIdentity_162 (ψ.comp (map i)) p a b κ (div_mul_cancel₀ _ hb').symm
    have hC : (ψ.comp (map i)).comp C = (ψ.comp C).comp i := by
      ext c
      simp only [RingHom.comp_apply, map_C]
    rw [hC, RingHom.comp_apply, (hψ _).mpr (hle _ hH)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hb')
  rw [← Polynomial.eval₂_map] at oneLeExpExp
  obtain ⟨α, hα⟩ := xIdentity_156 (ψ.comp C) (Polynomial.map_ne_zero hp0) oneLeExpExp
  have hsub : map i a - C α * map i b ∈ Q := by
    rw [← hψ, map_sub, map_mul, ← RingHom.comp_apply ψ C, ← hα, hκ, div_mul_cancel₀ _ hb',
      sub_self]
  obtain ⟨c, hc⟩ := mulMemP_3 i (idealBound_45 i _ (hgeImpl hsub)) hBNotMemRoots
  refine ⟨c, ?_⟩
  rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at hc
  have hcCImpl : ρ (C c) = algebraMap L F c := by
    have := ρ.commutes c
    rwa [MvPolynomial.algebraMap_eq] at this
  rw [div_eq_iff hb, hc, hcCImpl]

private theorem existsIntermediateFieldAdjoin_2 {F : Type*} [Field F] [Algebra L F]
    (ρ : MvPolynomial ι L →ₐ[L] F) {s : Set F}
    (hs : ∀ x ∈ s, ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b) {x : F}
    (hx : x ∈ IntermediateField.adjoin L s) : ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c =>
    refine ⟨C c, 1, by simp, ?_⟩
    have := ρ.commutes c
    rw [MvPolynomial.algebraMap_eq] at this
    rw [this, map_one, div_one]
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + b * a', b * b', by simp [hb, hb'], ?_⟩
    rw [div_add_div _ _ hb hb', map_add, map_mul, map_mul, map_mul]
  | inv x _ hx =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    by_cases ha : ρ a = 0
    · exact ⟨0, 1, by simp, by simp [ha]⟩
    · exact ⟨b, a, ha, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    rw [div_mul_div_comm, map_mul, map_mul]

end Roots

theorem hprimeHcone : ArithmeticAbelianHeightsCondition_176 := by
  intro hprime g M hM τ hτ L _ _ i _ _ hdefImpl _ F _ _ ρ hcone k hk
  have hQ : (idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M).IsPrime := by
    have h := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
    have he : idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) =
        idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
      simp only [idealMvPolynomial_7, idealMvPolynomial_3, one_mul, Equiv.refl_apply]
    rwa [he] at h
  have hle : ∀ p ∈ RingHom.ker ρ, map i p ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
    intro p hp
    rw [hcone] at hp
    rw [← hdefImpl]
    exact Ideal.mem_map_of_mem _ hp
  have hgeImpl : idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ≤ Ideal.map (map i) (RingHom.ker ρ) := by
    rw [hcone, hdefImpl]
  obtain ⟨a, b, hb, hab⟩ := existsIntermediateFieldAdjoin_2 ρ (x := (k : F)) (fun x hx => by
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨_, _, h0, rfl⟩) k.2
  have hInstFintypeNeZero : IsAlgebraic L (k : F) := by
    obtain ⟨p, hp0, hpk⟩ := hk
    refine ⟨p, hp0, ?_⟩
    have h := congrArg (algebraMap (intermediateFieldInProof_4 hM ρ) F) hpk
    rwa [map_zero, ← Polynomial.aeval_algebraMap_apply] at h
  rw [hab] at hInstFintypeNeZero
  obtain ⟨c, hc⟩ := algebraMapIdentity_227 i ρ _ hQ hle hgeImpl a b hb hInstFintypeNeZero
  exact ⟨c, Subtype.ext (by rw [hab, hc]; rfl)⟩

end Arithmetic.AbelianHeights
