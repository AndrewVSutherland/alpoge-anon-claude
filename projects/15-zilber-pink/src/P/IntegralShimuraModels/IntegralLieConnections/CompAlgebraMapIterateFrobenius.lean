import P.IntegralShimuraModels.IntegralLieConnections.IsAlgClosedFiniteTypeCondition
import P.IntegralShimuraModels.IntegralLieConnections.AlgebraMapFactoria
import P.IntegralShimuraModels.IntegralAffineCharts.JacLie
import P.IntegralShimuraModels.IntegralLieConnections.HaveIFlat
import P.IntegralShimuraModels.IntegralLieConnections.HaveIExpChar
import P.IntegralShimuraModels.EtaleCompletions.ResidueFiniteField

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.C.submoduleInProof_25
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimura.L
open matrixInProof_3 (DepTauCardDepData)
open Ideal.Quotient (mk mk_surjective)
variable {s : DepTauCardDepData} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : RangeIsAlgClosedCondition B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def MulSemiringActionCarrier (g : FlipCondition s.N U) : FlipCondition s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def detIdealIdentity (g : FlipCondition s.N U) : U := m * (2 * (isKillingDistinct s.L U).det) * (g.det * (MulSemiringActionCarrier J g).det)
abbrev Yv (s : DepTauCardDepData) := Option (Fin s.N × Fin s.N)
abbrev toLexInProof (s : DepTauCardDepData) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def idealIdentity (y : Yv s → U) : FlipCondition s.N U := of fun i j => y (some (i, j))
def aevalNeEval (φ : B →+* U) (n : Fin s.N → U) (y : Yv s → U) : toLexInProof s → U
  | none => y none * detIdealIdentity m J (idealIdentity y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (idealIdentity y * P.ad φ (φ ∘ P.h) - matrixMembership s U * idealIdentity y) p.1 p.2
  | some (.inr (some i, p)) => (idealIdentity y * (P.c i).map φ - ad s.L U (fun a => idealIdentity y a i) * idealIdentity y) p.1 p.2
def subringMvPolynomial (φ : B →+* U) (n : Fin s.N → U) (g : FlipCondition s.N U) : Prop :=
  matrixSubmoduleZMod P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (detIdealIdentity m J g)
theorem mulEqSum_11 (g : FlipCondition s.N U) (a : MatrixMvPolynomialCondition s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem mulIdentity_1039 (g : FlipCondition s.N U) (a : MatrixMvPolynomialCondition s.N U) (b) :
    (MulSemiringActionCarrier J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [MulSemiringActionCarrier, h, mulVec, dotProduct, mulEqSum_11]
theorem detIdentity_4 (L : LieLattice s.N) (ψ : U →+* U') : ψ (isKillingDistinct L U).det = (isKillingDistinct L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [isKillingDistinct]))
theorem mapMatrixApplyIteEq (ψ : U →+* U') (g : FlipCondition s.N U) : ψ (detIdealIdentity m J g) = detIdealIdentity m J (g.map ψ) := by
  have a : ψ.mapMatrix (isKillingDistinct s.L U) = isKillingDistinct s.L U' := by ext; simp [isKillingDistinct]
  have b : ψ.mapMatrix (MulSemiringActionCarrier J g) = MulSemiringActionCarrier J (g.map ψ) := by ext; simp [MulSemiringActionCarrier, apply_ite ψ]
  simp only [detIdealIdentity, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : Yv s → U} {g g' : FlipCondition s.N U}
theorem rowEqSum (ψ : U →+* U') (i) : ψ (aevalNeEval P m J φ n y i) = aevalNeEval P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [aevalNeEval, map_sub, map_mul, map_one, mapMatrixApplyIteEq]; rfl
  · simp [aevalNeEval, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : FlipCondition s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, continuousMatrixEq, matrixMembershipIdentity]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : FlipCondition s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, algebraMapIdentity_2]; rfl) p.1 p.2
theorem valueEqZero_522 (h : aevalNeEval P m J φ n y = 0) (ψ : U →+* U') : aevalNeEval P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (rowEqSum ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem isUnitSubfield (h : IsUnit (detIdealIdentity m J g)) : IsUnit (m : U) ∧ subfieldInProof_2 s U ∧ IsUnit g.det ∧ IsUnit (MulSemiringActionCarrier J g).det := by
  simpa only [detIdealIdentity, subfieldInProof_2, IsUnit.mul_iff, and_assoc] using h
theorem mvPolynomialPolynomial_3 (h : aevalNeEval P m J φ n y = 0) : subringMvPolynomial P m J φ n (idealIdentity y) :=
  have u : IsUnit (detIdealIdentity m J (idealIdentity y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨continuousMatrix_5 ((isUnit_iff_isUnit_det _).2 (isUnitSubfield u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem subringMvPolynomial.ex (h : subringMvPolynomial P m J φ n g) : ∃ y, idealIdentity y = g ∧ aevalNeEval P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (mulIdentity_534 h.1 i)) p.1 p.2
theorem yIdentity_97 (h : aevalNeEval P m J φ n y = 0) (h' : aevalNeEval P m J φ n y' = 0) (e : idealIdentity y = idealIdentity y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (mvPolynomialPolynomial_3 h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem mulEqOne_117 {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem iMembership_6 {M : FlipCondition s.N U} {x : MatrixMvPolynomialCondition s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem valueEqZero_159 {a : MatrixMvPolynomialCondition s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (algebraMapIdentity_2 _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (matrixInProof_14 _ _).map_zero)
include hI
theorem toPIdentity (h : subringMvPolynomial P m J φ n g) (h' : subringMvPolynomial P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := isUnitSubfield h'.2.2
  obtain ⟨-, a1, a2⟩ := isUnitEqMatrixMembership h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have a4Impl : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 a4Impl
  rw [map_add, map_one, add_eq_left] at a4Impl
  obtain ⟨a, rfl⟩ := valuationBound_6 k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, addIdentity_2, add_mul, add_mul, mul_add, mul_add, atTopElim hI (valueEqZero_159 (a := D *ᵥ x) fun i => iMembership_6 fun j =>
      I.mul_mem_right _ (matrixEqZero_15.1 a4Impl i j)) a4Impl] at this
    linear_combination (norm := noncomm_ring) -this
  have ackBound_2 : matrixMembership s U *ᵥ a = 0 := injectiveInProof_32 k ((matrixMembershipIdentity_3 s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (matrixInProof_14 _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, mulIdentity_1039]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← mulEqOne_117 o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun ackBound_2 b), mul_zero]
      rfl)
  rw [← a3, this, matrixIdentity_13, map_zero, add_zero, one_mul]
theorem mvPolynomialEqT (ok : P.SubringLamCondition) {G : FlipCondition s.N (U ⧸ I)} (h : subringMvPolynomial P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, subringMvPolynomial P m J φ n g ∧ q g = G := by
  have un {g : FlipCondition s.N U} (e : q g = G) : IsUnit (detIdealIdentity m J g) := isUnitInProof_51 I ((sq I).trans hI) _ (by
    rw [mapMatrixApplyIteEq]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := existsLeftInvLie s B U P φ ok (isUnitSubfield (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (matrixEqZero_15.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ MulSemiringActionCarrier J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(MulSemiringActionCarrier J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => iMembership_6 fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (isUnitSubfield (un c)).2.2.2, one_mulVec]⟩
  have hb b := (mulIdentity_1039 J g a b).symm.trans (congrFun hb b)
  have d := valueEqZero_159 ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨matrixMulAssoc_6 gi ⟨isUnitIdeal_2 hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := atTopElim hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, addIdentity_2, mulIdentity_3]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := matrixMembershipIdentity_3 s a
    rw [show matrixMembership s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), matrixIdentity_13, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev mvPolynomialIdeal_2 := MvPolynomial (Yv s) B₁ ⧸ Ideal.span (Set.range (aevalNeEval P m J ((C : B₁ →+* MvPolynomial (Yv s) B₁).comp φ) (C ∘ n) X))
def derivationGtGt_2 (j : Yv s) : mvPolynomialIdeal_2 P m J φ n := mk _ (X j)
def algebraMapIdeal : B₁ →+* mvPolynomialIdeal_2 P m J φ n := algebraMap _ _
theorem valueEqZero_682 : aevalNeEval P m J ((algebraMapIdeal P m J φ n).comp φ) (algebraMapIdeal P m J φ n ∘ n) (derivationGtGt_2 P m J φ n) = 0 := funext fun i =>
  (rowEqSum (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem aevalIdentity_23 (c : B₁ →+* U) (h : aevalNeEval P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : mvPolynomialIdeal_2 P m J φ n →+* U, θ.comp (algebraMapIdeal P m J φ n) = c ∧ θ ∘ derivationGtGt_2 P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (rowEqSum _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem idealQuotientEq {θ θ' : mvPolynomialIdeal_2 P m J φ n →+* U} (a : θ.comp (algebraMapIdeal P m J φ n) = θ'.comp (algebraMapIdeal P m J φ n))
    (b : θ ∘ derivationGtGt_2 P m J φ n = θ' ∘ derivationGtGt_2 P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem valueEqZero_1431 (θ : mvPolynomialIdeal_2 P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (algebraMapIdeal P m J φ n) = c) :
    aevalNeEval P m J (c.comp φ) (c ∘ n) (θ ∘ derivationGtGt_2 P m J φ n) = 0 := e ▸ valueEqZero_522 (valueEqZero_682 P m J φ n) θ
variable (m J φ n) in
theorem t2SpaceEqSource (ok : P.SubringLamCondition) : (algebraMapIdeal P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := valueEqZero_1431 θ.toRingHom θ.comp_algebraMap
    have b := valueEqZero_1431 θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (idealQuotientEq (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (yIdentity_97 a b (toPIdentity ((sq I).symm.trans hI) (mvPolynomialPolynomial_3 a) (mvPolynomialPolynomial_3 b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := valueEqZero_1431 θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := mvPolynomialEqT (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (mvPolynomialPolynomial_3 a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := aevalIdentity_23 _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (idealQuotientEq ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (yIdentity_97 (valueEqZero_522 h (mk I)) a e))⟩
end
theorem detNeZero_36 {K : Type} [Field K] {g : FlipCondition s.N K} (u : IsUnit g) (k : IsUnit (isKillingDistinct s.L K).det) : ∃ J, (MulSemiringActionCarrier J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : MatrixMvPolynomialCondition s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [mulEqSum_11, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, pairIdentity, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := injectiveInProof_32 k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), matrixIdentity_13, map_zero, zero_mul]; rfl))
    exact pairIdentity (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (mulIdentity_1039 _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem mulIdentity_754 {d : Derivation ℤ U U} {a : MatrixMvPolynomialCondition s.N U} (h : subringMvPolynomial P m J φ n g) (z : ∀ b, d (n b) = 0) (c : addSubgroupLam P φ g d a) :
    MulSemiringActionCarrier J g *ᵥ a = fun b => if s.w b = 1 then (g * P.isIntegralToSubring φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.isIntegralToSubring φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [mulIdentity_1039]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := injectiveInProof_32 (isUnitSubfield h.2.2).2.1.2 (by rw [← matrixSumApplyEq_2, matrixMembershipIdentity_2 h.1, matrixMembershipEqZero_2, matrixIdentity_13, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (mulEqAdd_9 d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq, matrixMembershipIdentity_2 h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.isIntegralToSubring φ d *ᵥ φ ∘ P.h) = matrixMembership s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', matrixMembership, mulVec_diagonal,
    ← mul_assoc, mulEqOne_117 o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (FlipCondition s.N ℚ)}
variable (P 𝒬 S) in
structure filterInProof_5 : Prop where
  ok : P.SubringLamCondition
  kl : IsUnit (isKillingDistinct s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, subsemiringDep P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, matrixSubmoduleZMod P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvPolynomialInProof_467 P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (mvPolynomialInProof_482 δ Q)
variable (𝒬 S) in
def rootsInProof (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((mvPolynomialInProof_482 δ Q).coeff e).num : k) = 0 → (mvPolynomialInProof_482 δ Q).coeff e = 0
theorem numEqZeroCastEqZero : rootsInProof 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem subsemiringDepIffMvPolynomial (gi : matrixSubmoduleZMod P φ g) (ψ : U →+* U') : subsemiringDep P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((mvPolynomialInProof_467 P φ g Q).coeff e) = 0 :=
  (and_iff_right (continuousMatrixRingHom P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← mvPolynomialIffCastRingHom P (continuousMatrixRingHom P gi ψ).1, ← mvPolynomialIdentity_230 P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def SubMatrixRelEqCases (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : Yv s → ℂ) : Prop := aevalNeEval P 1 J ε n y = 0 ∧ subsemiringDep P 𝒬 ε (idealIdentity y)
variable (hy : filterInProof_5 P 𝒬 S)
include hy
theorem existsCharZeroIsAlgClosed_3 (gi : matrixSubmoduleZMod P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → subsemiringDep P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), rootsInProof 𝒬 S k → subsemiringDep P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (mvPolynomialInProof_482 δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (mvPolynomialInProof_482 δ Q).coeff e ≠ 0, (((mvPolynomialInProof_482 δ (Q δ)).coeff (e δ)).den * (mvPolynomialInProof_467 P φ g (Q δ)).coeff (e δ) -
    ((mvPolynomialInProof_482 δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (continuousMatrixRingHom P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((mvPolynomialInProof_467 P φ g Q).coeff e) = ((mvPolynomialInProof_482 δ Q).coeff e : ℚ) := by
      rw [← coeff_map, mvPolynomialIdentity_230 P φ g gi.1, o Q q, coeff_map]; rfl
    refine (subsemiringDepIffMvPolynomial gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (mvPolynomialInProof_482 δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (subsemiringDepIffMvPolynomial gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem isAlgClosedDistinct {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : SubMatrixRelEqCases P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : mvPolynomialIdeal_2 P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : mvPolynomialIdeal_2 P 1 J φ n →+* ℂ) x, θ.comp (algebraMapIdeal P 1 J φ n) = x → θ r ≠ 0 →
      SubMatrixRelEqCases P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ derivationGtGt_2 P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : mvPolynomialIdeal_2 P 1 J φ n →+* k, θ.comp (algebraMapIdeal P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := aevalIdentity_23 c h.1
  obtain ⟨r, r1, r2⟩ := existsCharZeroIsAlgClosed_3 hy (mvPolynomialPolynomial_3 (valueEqZero_682 P 1 J φ n)).1
  obtain ⟨b, b1Impl, b2Impl⟩ := IntegralAffineCharts.R.idealMembership_2 (t2SpaceEqSource 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ numEqZeroCastEqZero h.2)
  exact ⟨r, b, b1Impl, fun η x e u => ⟨valueEqZero_1431 η e, e ▸ r1 η u⟩, b2Impl⟩
theorem charpolyIdentity (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, SubMatrixRelEqCases P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := detNeZero_36 h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := subringMvPolynomial.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, b1Impl, b2Impl, b3Impl⟩ := isAlgClosedDistinct hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => b1Impl (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := b3Impl ℂ _ u
  have := b2Impl θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem valuationIdentity_6 {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, SubMatrixRelEqCases P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      SubMatrixRelEqCases P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ SubMatrixRelEqCases P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := jLeRingHom_3 _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, b1Impl, b2Impl, b3Impl⟩ := isAlgClosedDistinct hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine b1Impl (o (Ideal.subset_span fun V x u => ?_))
    have := IntegralAffineCharts.R.isAlgClosedResidueField_2 (V := V)
    obtain ⟨θ, c, v⟩ := b3Impl _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := IntegralAffineCharts.R.residueIdentity_4 (t2SpaceEqSource 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ b2Impl (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem idealIsGeneral (smImpl : φ.Etale) (gi : matrixSubmoduleZMod P φ g) {k : Type} [Field k] (θ : U →+* k) (z : rootsInProof 𝒬 S k) (h : subsemiringDep P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → subsemiringDep P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := existsCharZeroIsAlgClosed_3 hy gi
  have smImpl := (φ.etale_iff_formallyUnramified_and_smooth.1 smImpl).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := isReducedInProof_2 haveIFlat φ smImpl
  have := finiteTypeInProof_6 φ (RingHom.smooth_def.1 smImpl).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (subsemiringDepIffMvPolynomial gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, rEqZero_9 (rEqZero_8 φ smImpl) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (subsemiringDepIffMvPolynomial gi η).1 (r1 η v) Q q e
theorem etaleEqPow {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : FlipCondition s.N k} (h : subsemiringDep P 𝒬 x g) (un : subfieldInProof_2 s k) (z : rootsInProof 𝒬 S k) (lang : ∀ g : FlipCondition s.N k, Lie.IsUnitCondition s.L g → Commute g (matrixMembership s k) →
      (∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : FlipCondition s.N k, Lie.IsUnitCondition s.L u ∧ Commute u (matrixMembership s k) ∧
        (∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : FlipCondition s.N U) (y : U →+* k), ι.Etale ∧ subsemiringDep P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ subsemiringDep_22 h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := isUnitEqMatrixMembership h'.1 h.1
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [castRingHomEqMvPolynomial_3, h'.2 Q q]; exact sub_eq_zero.1 ((mvPolynomialIffCastRingHom P h.1.1).2 (h.2 Q q))
  have i : subsemiringDep P 𝒬 x (u * g) := ⟨matrixMulAssoc_6 h.1 ⟨u1.1, u1.2, primrecGtUnpair⟩, fun Q q => by rw [castRingHomEqMvPolynomial_3, wittVector Q q, ← castRingHomEqMvPolynomial, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, hRLeY⟩ := localizationAwayIdentity P (C ((2 * (isKillingDistinct s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (isKillingDistinct s.L k).det = ((isKillingDistinct s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, b1Impl, rfl, b3Impl⟩ := haveIExpChar B _ k _ y p e hp he (localizationAwaySmooth existsLeftInvLie P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (hRLeY ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := idealIsGeneral hy b1Impl (continuousMatrixRingHom P (localizationAwayInProof_3 P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, IntegralAffineCharts.R.etaleInProof_2 b1Impl (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext b3Impl))⟩
variable {M : ℕ} (ez : IntegralAffineCharts.SubmoduleSubalgebraMonoConditionData (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include ez
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : SubMatrixRelEqCases P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : mvPolynomialIdeal_2 P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (algebraMapIdeal P m J (.id B) (Nat.cast ∘ n))) = x ∧
        subsemiringDep P 𝒬 ((algebraMap _ (Localization.Away e)).comp (algebraMapIdeal P m J (.id B) (Nat.cast ∘ n)))
          (idealIdentity (algebraMap _ (Localization.Away e) ∘ derivationGtGt_2 P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to Yv s → V using v
  have a : subringMvPolynomial P 1 J x (x ∘ Nat.cast ∘ n) (idealIdentity y) := mvPolynomialPolynomial_3 (funext fun i => Subtype.ext ((rowEqSum V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := isUnitSubfield a.2.2
  obtain ⟨y', b, c⟩ := subringMvPolynomial.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := aevalIdentity_23 (φ := .id B) x c
  have etaleLam := t2SpaceEqSource m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := mvPolynomialPolynomial_3 (valueEqZero_682 P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := algebraMapIdeal P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (isUnitSubfield gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := IntegralAffineCharts.R.aevalIdentity_5 _ _ _ ((IntegralAffineCharts.R.etaleIff_2 ez _).2 (PadicEtaleCharts.E.equivEqZero (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ etaleLam))) 0 (.inl rfl)
  obtain ⟨e, e3Impl, e4⟩ := e2 V θ (by simp)
  obtain ⟨e5, -, e6, -⟩ := e1 e e3Impl
  obtain ⟨r, r1, r2⟩ := idealIsGeneral hy etaleLam gi.1 (V.subtype.comp θ) numEqZeroCastEqZero (by
    have := h.2
    rwa [show idealIdentity (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (e4 ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using e5), e6, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem supIdentity (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := IntegralAffineCharts.R.pts ez (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (IntegralAffineCharts.R.isRegularInProof_4 ez (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end PureShimuraBounds.C.submoduleInProof_25
