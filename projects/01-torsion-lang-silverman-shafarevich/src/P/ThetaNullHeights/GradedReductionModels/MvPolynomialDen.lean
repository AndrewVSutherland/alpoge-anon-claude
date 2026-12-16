module
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.ThetaNullHeights.GradedReductionModels.ExistsIsLocalizationAway
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition TensorProduct

section directSumInProof_2

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  (J : Ideal A)

abbrev submoduleInProof_509 (d : ℕ) : Submodule k (A ⧸ J) := (𝒜 d).map (Ideal.Quotient.mkₐ k J).toLinearMap

def directSumSubmodule : A →+ DirectSum ℕ fun d => submoduleInProof_509 𝒜 J d :=
  (DirectSum.map fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

variable {𝒜 J}

theorem idealIdentity_140 (a : A) (d : ℕ) :
    (directSumSubmodule 𝒜 J a d : A ⧸ J) = Ideal.Quotient.mk J (DirectSum.decompose 𝒜 a d) := by
  rfl

theorem valueEqZero_1397 (hJImpl : J.IsHomogeneous 𝒜) {a : A} (ha : a ∈ J) :
    directSumSubmodule 𝒜 J a = 0 := by
  ext d
  rw [idealIdentity_140]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJImpl d ha)

theorem subEqZeroMapSubEq_3 (hJImpl : J.IsHomogeneous 𝒜) {a b : A}
    (h : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b) :
    directSumSubmodule 𝒜 J a = directSumSubmodule 𝒜 J b := by
  rw [← sub_eq_zero, ← map_sub]
  exact valueEqZero_1397 hJImpl (Ideal.Quotient.eq.mp h)

theorem directSumEqIdeal (a : A) :
    DirectSum.coeAddMonoidHom (submoduleInProof_509 𝒜 J) (directSumSubmodule 𝒜 J a) = Ideal.Quotient.mk J a := by
  have key : ∀ x : DirectSum ℕ fun d => 𝒜 d, DirectSum.coeAddMonoidHom (submoduleInProof_509 𝒜 J)
      (DirectSum.map (fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom) x) =
      Ideal.Quotient.mk J (DirectSum.coeAddMonoidHom 𝒜 x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | of d y => rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  change DirectSum.coeAddMonoidHom _ (DirectSum.map _ (DirectSum.decompose 𝒜 a)) = _
  rw [key]
  congr 1
  exact (DirectSum.decompose 𝒜).symm_apply_apply a

variable (𝒜 J) in
abbrev directSumDecompositionInProof (hJImpl : J.IsHomogeneous 𝒜) : DirectSum.Decomposition (submoduleInProof_509 𝒜 J) where
  decompose' y := directSumSubmodule 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective y)
  left_inv y := by
    rw [directSumEqIdeal]
    exact Function.surjInv_eq _ y
  right_inv z := by
    have hmkImpl : ∀ a : A, directSumSubmodule 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J a)) = directSumSubmodule 𝒜 J a :=
      fun a => subEqZeroMapSubEq_3 hJImpl (Function.surjInv_eq _ _)
    induction z using DirectSum.induction_on with
    | zero =>
      beta_reduce
      rw [map_zero, ← map_zero (Ideal.Quotient.mk J), hmkImpl, map_zero]
    | of d y =>
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      rw [DirectSum.coeAddMonoidHom_of]
      change directSumSubmodule 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J x)) = _
      rw [hmkImpl, directSumSubmodule, AddMonoidHom.comp_apply]
      change DirectSum.map _ (DirectSum.decompose 𝒜 x) = _
      rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.map_of]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (submoduleInProof_509 𝒜 J) x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (submoduleInProof_509 𝒜 J) y)
      beta_reduce at hx hy ⊢
      rw [map_add, ← ha, ← hb, ← map_add, hmkImpl, map_add, ← hmkImpl a, ← hmkImpl b, ha, hb, hx, hy]

variable (𝒜 J) in
abbrev gradedAlgebraSubmodule (hJImpl : J.IsHomogeneous 𝒜) : GradedAlgebra (submoduleInProof_509 𝒜 J) :=
  { directSumDecompositionInProof 𝒜 J hJImpl with
    one_mem := by
      rw [← map_one (Ideal.Quotient.mkₐ k J)]
      exact Submodule.mem_map_of_mem SetLike.GradedOne.one_mem
    mul_mem := by
      rintro i j - - ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      change Ideal.Quotient.mk J x * Ideal.Quotient.mk J y ∈ _
      rw [← map_mul]
      exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k J).toLinearMap) (SetLike.GradedMul.mul_mem hx hy) }

end directSumInProof_2

section Helpers

theorem isLocalizationNonZeroDivisors {Q L : Type} [CommRing Q] [Field L] [Algebra Q L]
    (hs : ∀ x : L, ∃ a b : Q, algebraMap Q L b ≠ 0 ∧ x * algebraMap Q L b = algebraMap Q L a)
    (hk : ∀ z : Q, algebraMap Q L z = 0 → ∃ s : Q, algebraMap Q L s ≠ 0 ∧ s * z = 0) :
    IsLocalization ((nonZeroDivisors L).comap (algebraMap Q L)) L := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun x => ?_, fun {x y} h => ?_⟩
  · exact Ne.isUnit (mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mem_comap.mp s.2))
  · obtain ⟨a, b, hb, h⟩ := hs x
    exact ⟨(a, ⟨b, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb)⟩), h⟩
  · obtain ⟨s, hs0, hs⟩ := hk (x - y) (by rw [map_sub, h, sub_self])
    refine ⟨⟨s, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hs0)⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    exact hs

theorem vDvdU {A : Type} [CommRing A] [IsDomain A] {a b u v : A} (ha : a ≠ 0)
    (hb : IsSMulRegular (QuotSMulTop a A) b) (hvImpl : v ≠ 0) {m n : ℕ} (h₁ : v ∣ a ^ m * u)
    (h₂ : v ∣ b ^ n * u) : v ∣ u := by
  have step : ∀ x y : A, b * x = a * y → a ∣ x := by
    intro x y h
    have h0 : (Submodule.Quotient.mk x : QuotSMulTop a A) = 0 := by
      apply hb
      change b • Submodule.Quotient.mk x = b • (0 : QuotSMulTop a A)
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, h]
      exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h0
    exact ⟨z, hz.symm⟩
  have hPowEqBy_355 : ∀ (m : ℕ) (x y : A), b * x = a ^ m * y → a ^ m ∣ x := by
    intro m
    induction m with
    | zero => intro x y _; exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ m ih =>
      intro x y h
      obtain ⟨x', rfl⟩ := step x (a ^ m * y) (by rw [h, pow_succ']; ring)
      have h' : b * x' = a ^ m * y := mul_left_cancel₀ ha (by rw [pow_succ'] at h; linear_combination h)
      obtain ⟨t, rfl⟩ := ih x' y h'
      exact ⟨t, by ring⟩
  have hPowEqBy_424 : ∀ (n : ℕ) (x y : A), b ^ n * x = a ^ m * y → a ^ m ∣ x := by
    intro n
    induction n with
    | zero => intro x y h; exact ⟨y, by rw [pow_zero, one_mul] at h; exact h⟩
    | succ n ih =>
      intro x y h
      obtain ⟨t, ht⟩ := ih (b * x) y (by rw [← h]; ring)
      exact hPowEqBy_355 m x t ht
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have h : b ^ n * w₁ = a ^ m * w₂ := mul_left_cancel₀ hvImpl (by linear_combination (-b ^ n) * hw₁ + a ^ m * hw₂)
  obtain ⟨t, rfl⟩ := hPowEqBy_424 n w₁ w₂ h
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero m ha) (by linear_combination hw₁)⟩

theorem algebraMapIdentity_248 {R K : Type} [CommRing R] [Field K] [Algebra R K] {h : R}
    (hh : algebraMap R K h ≠ 0) {x : K} (hx : x ∈ localizationAwayMap K h) :
    ∃ (m : ℕ) (r : R), algebraMap R K h ^ m * x = algebraMap R K r := by
  unfold localizationAwayMap at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hh, map_one]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * h ^ n + s * h ^ m, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * s, by rw [map_mul, ← hr, ← hs]; ring⟩

theorem powMemS_3 {k R B : Type} [CommRing k] [CommRing R] [CommRing B] (f : R →+* B)
    (h : R) (hB : ∀ b : B, ∃ (m : ℕ) (r : R), f h ^ m * b = f r) (S : Subring (k ⊗[ℤ] B))
    (hS : ∀ a r, a ⊗ₜ[ℤ] f r ∈ S) (z : k ⊗[ℤ] B) : ∃ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m * z ∈ S := by
  have hpowImpl : ∀ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m ∈ S := fun m => S.pow_mem (hS 1 h) m
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨m, r, hr⟩ := hB b
    refine ⟨m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr]
    exact hS a r
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : ((1 : k) ⊗ₜ[ℤ] f h) ^ (m + n) * (x + y) =
        ((1 : k) ⊗ₜ[ℤ] f h) ^ n * (((1 : k) ⊗ₜ[ℤ] f h) ^ m * x) +
          ((1 : k) ⊗ₜ[ℤ] f h) ^ m * (((1 : k) ⊗ₜ[ℤ] f h) ^ n * y) := by ring
    rw [e]
    exact S.add_mem (S.mul_mem (hpowImpl n) hm) (S.mul_mem (hpowImpl m) hn)

theorem finiteTypeChart_2 {R K ι : Type} [CommRing R] [Field K] [Algebra R K] [hR : Algebra.FiniteType ℤ R]
    [Finite ι] (h : R) (y : ι → K) (c : ι) : Algebra.FiniteType ℤ (chartImpl (localizationAwayMap K h) y c) := by
  have h₁ : Algebra.FiniteType R (localizationAwayMap K h) := by
    constructor
    rw [Subalgebra.fg_top]
    exact ⟨{(algebraMap R K h)⁻¹}, by simp [localizationAwayMap]⟩
  have h₂ : Algebra.FiniteType ℤ (localizationAwayMap K h) := Algebra.FiniteType.trans (S := R) inferInstance h₁
  exact Algebra.FiniteType.trans (S := localizationAwayMap K h) h₂ inferInstance

theorem submonoidNeAlgebraMap_2 {R K ι : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [hR : Algebra.FiniteType ℤ R] [Finite ι] (h : R) {y : ι → K} (hy : ∀ a, y a ≠ 0) (a c : ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] localizationAwayMap K h) L] [Algebra (localizationAwayMap K h) L]
      (S : Submonoid (k ⊗[ℤ] localizationAwayMap K h)) [IsLocalization S L], (N : k) ≠ 0 →
      (∀ b : localizationAwayMap K h, algebraMap (localizationAwayMap K h) L b = algebraMap (k ⊗[ℤ] localizationAwayMap K h) L (1 ⊗ₜ b)) →
        (1 : L) ⊗ₜ[localizationAwayMap K h] (⟨y a / y c, chartMembership y a c⟩ : chartImpl (localizationAwayMap K h) y c) ∈
          nonZeroDivisors (L ⊗[localizationAwayMap K h] chartImpl (localizationAwayMap K h) y c) :=
  haveI := finiteTypeChart_2 h y c
  submonoidNeAlgebraMap fun e =>
    div_ne_zero (hy a) (hy c) (congrArg Subtype.val e)

theorem polynomialNeZero_21 {k : Type} [Field k] {q : Polynomial k} (hq : q.Separable) {ω : k}
    (hω : q.IsRoot ω) : (q /ₘ (Polynomial.X - Polynomial.C ω)).eval ω ≠ 0 := by
  intro h
  have h₁ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω
  have h₂ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr h)
  refine Polynomial.not_isUnit_X_sub_C ω (hq.squarefree _ ⟨(q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ
    (Polynomial.X - Polynomial.C ω), ?_⟩)
  calc q = (Polynomial.X - Polynomial.C ω) * (q /ₘ (Polynomial.X - Polynomial.C ω)) := h₁.symm
    _ = (Polynomial.X - Polynomial.C ω) * ((Polynomial.X - Polynomial.C ω) *
        ((q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ (Polynomial.X - Polynomial.C ω))) := by rw [h₂]
    _ = _ := by ring

end Helpers

theorem mvPolynomialIsWeightedHomogeneous {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {w : σ → ℕ}
    {d : ℕ} {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w d) :
    (MvPolynomial.map f G).IsWeightedHomogeneous w d := by
  intro e he
  rw [coeff_map] at he
  exact hG fun h => he (by rw [h, map_zero])

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k)

def mvPolynomialDen : 𝒞.subalgebraInProof_17 →+* MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω :=
  Ideal.Quotient.lift 𝒞.I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k))) fun _ hG =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

theorem zModEqIdeal (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.mvPolynomialDen u ω (𝒞.zMod_22 G) = Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := rfl

theorem zModEqAlgebraMap (N : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.mvPolynomialDen u ω (𝒞.zMod_22 (C (N : ℤ) * G)) =
      algebraMap k _ (N : k) * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  rw [zModEqIdeal, map_mul, map_mul, map_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    map_natCast]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
theorem isHomogeneousWeightedHomogeneous {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hu : u.IsWeightedHomogeneous 𝒞.expBound 0) :
    (𝒞.idealMvPolynomial_14 u ω).IsHomogeneous (weightedHomogeneousSubmodule k 𝒞.expBound) := by
  classical
  set H : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) := {G | G ∈ 𝒞.I ∧ ∃ d, G.IsWeightedHomogeneous 𝒞.expBound d}
  have hmapImpl : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) =
      Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_mono fun G hG => hG.1))
    rintro _ ⟨G, hG, rfl⟩
    rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule ℤ 𝒞.expBound) G, map_sum]
    refine Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨_, ⟨?_, i, ?_⟩, rfl⟩
    · change ((weightedDecomposition ℤ 𝒞.expBound).decompose' G i : MvPolynomial _ ℤ) ∈ 𝒞.I
      rw [weightedDecomposition.decompose'_apply]
      exact 𝒞.submoduleIdentity G hG i
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (DirectSum.decompose _ G i).2
  have hS : 𝒞.idealMvPolynomial_14 u ω = Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H ∪
      {MvPolynomial.map (Int.castRingHom k) u - C ω}) := by
    rw [Ideal.span_union, ← hmapImpl]
    rfl
  rw [hS]
  apply Ideal.homogeneous_span
  rintro x (⟨G, ⟨-, d, hG⟩, rfl⟩ | hx)
  · exact ⟨d, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvPolynomialIsWeightedHomogeneous _ hG)⟩
  · rw [Set.mem_singleton_iff.mp hx]
    refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvPolynomialIsWeightedHomogeneous _ hu)
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_C _ _)

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem idealNeMvPolynomial [(𝒞.idealMvPolynomial_14 u ω).IsPrime] {Φ : Polynomial ℤ} (hΦ : Polynomial.aeval u Φ ∈ 𝒞.I)
    (hsep : (Φ.map (Int.castRingHom k)).Separable) (hω : (Φ.map (Int.castRingHom k)).IsRoot ω) :
    ∃ e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k, Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) e ≠ 0 ∧
      ∀ G ∈ 𝒞.idealMvPolynomial_14 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
  set q := Φ.map (Int.castRingHom k)
  set v := MvPolynomial.map (Int.castRingHom k) u
  set Ψ := q /ₘ (Polynomial.X - Polynomial.C ω)
  refine ⟨Polynomial.aeval v Ψ, fun h => ?_, fun G hG => ?_⟩
  · have hvImpl : Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) v = algebraMap k _ ω := by
      rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have e : Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) (Polynomial.aeval v Ψ) =
        Polynomial.aeval (Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) v) Ψ :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (𝒞.idealMvPolynomial_14 u ω)) v Ψ).symm
    rw [e, hvImpl, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact polynomialNeZero_21 hsep hω ((map_eq_zero_iff _ (algebraMap k _).injective).mp h)
  · have key : Polynomial.aeval v Ψ * (v - C ω) ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
      have h₁ : Polynomial.aeval v Ψ * (v - C ω) = Polynomial.aeval v q := by
        conv_rhs => rw [← Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω]
        rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have h₂ : Polynomial.aeval v q = MvPolynomial.map (Int.castRingHom k) (Polynomial.aeval u Φ) := by
        show Polynomial.aeval v (Φ.map (Int.castRingHom k)) = _
        rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, algebraMap_int_eq]
        exact Polynomial.aeval_algHom_apply (MvPolynomial.map (Int.castRingHom k)).toIntAlgHom u Φ
      rw [h₁, h₂]
      exact Ideal.mem_map_of_mem _ hΦ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hG
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_add, show Polynomial.aeval v Ψ * (c * (v - C ω)) = c * (Polynomial.aeval v Ψ * (v - C ω)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ key)

theorem isLocalizationEqAlgebraMap [(𝒞.idealMvPolynomial_14 u ω).IsPrime] {e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k}
    (he : Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) e ≠ 0)
    (hkill : ∀ G ∈ 𝒞.idealMvPolynomial_14 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)))
    {B : Type} [CommRing B] [Algebra 𝒞.subalgebraInProof_17 B] (h : 𝒞.subalgebraInProof_17)
    (hB : ∀ b : B, ∃ (m : ℕ) (r : 𝒞.subalgebraInProof_17),
      algebraMap 𝒞.subalgebraInProof_17 B h ^ m * b = algebraMap 𝒞.subalgebraInProof_17 B r)
    (hh : 𝒞.mvPolynomialDen u ω h ≠ 0) (L : Type) [Field L]
    [Algebra (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L]
    [IsFractionRing (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L] [Algebra B L]
    (hL : ∀ r, algebraMap B L (algebraMap 𝒞.subalgebraInProof_17 B r) =
      algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L (𝒞.mvPolynomialDen u ω r)) :
    ∃ (_ : Algebra (k ⊗[ℤ] B) L) (S : Submonoid (k ⊗[ℤ] B)), IsLocalization S L ∧
      ∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b) := by
  let φ : k ⊗[ℤ] B →ₐ[ℤ] L := Algebra.TensorProduct.productMap
    ((algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L).comp (algebraMap k _)).toIntAlgHom
    (algebraMap B L).toIntAlgHom
  have hφ : ∀ a b, φ (a ⊗ₜ b) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L
      (algebraMap k _ a) * algebraMap B L b := fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let μ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] k ⊗[ℤ] B :=
    aeval fun v => (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.subalgebraInProof_17 B (𝒞.zMod_22 (X v))
  have hμ : ∀ G, μ (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.subalgebraInProof_17 B (𝒞.zMod_22 G) := by
    intro G
    have : μ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := k) (B := B)).toRingHom.comp
          ((algebraMap 𝒞.subalgebraInProof_17 B).comp (Ideal.Quotient.mk 𝒞.I)) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro v
        simp [μ]
    exact RingHom.congr_fun this G
  have hCardEqLeMulOfPosLeft : ∀ G, φ (μ G) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L
      (Ideal.Quotient.mk _ G) := by
    intro G
    have : φ.toRingHom.comp μ.toRingHom =
        (algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L).comp (Ideal.Quotient.mk _) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change φ (μ (C a)) = _
        rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, hφ, map_one, mul_one, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap]
      · intro v
        change φ (μ (X v)) = _
        rw [MvPolynomial.aeval_X, hφ, map_one, map_one, one_mul, hL, zModEqIdeal, MvPolynomial.map_X]
        rfl
    exact RingHom.congr_fun this G
  have hrange : ∀ a r, a ⊗ₜ[ℤ] algebraMap 𝒞.subalgebraInProof_17 B r ∈ μ.range.toSubring := by
    intro a r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨C a * MvPolynomial.map (Int.castRingHom k) G, ?_⟩
    change μ (C a * _) = _
    rw [map_mul, hμ, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hMvPolynomialIdentity_16 : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ≤ RingHom.ker μ :=
    Ideal.map_le_iff_le_comap.mpr fun G hG => by
      have hG0Impl : 𝒞.zMod_22 G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG
      rw [Ideal.mem_comap, RingHom.mem_ker, hμ, hG0Impl, map_zero,
        TensorProduct.tmul_zero]
  have hinj := IsFractionRing.injective (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω) L
  let _ : Algebra (k ⊗[ℤ] B) L := φ.toRingHom.toAlgebra
  refine ⟨inferInstance, _, isLocalizationNonZeroDivisors (fun x => ?_) (fun z hz => ?_), fun b => ?_⟩
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω)) x
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨gb, hgb⟩ := Ideal.Quotient.mk_surjective (q : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω)
    refine ⟨μ ga, μ gb, ?_, ?_⟩
    · change φ (μ gb) ≠ 0
      rw [hCardEqLeMulOfPosLeft, hgb]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    · change x * φ (μ gb) = φ (μ ga)
      rw [hCardEqLeMulOfPosLeft, hCardEqLeMulOfPosLeft, hgb]
      exact hpq
  · change φ z = 0 at hz
    obtain ⟨m, hm⟩ := powMemS_3 (algebraMap 𝒞.subalgebraInProof_17 B) h hB μ.range.toSubring hrange z
    obtain ⟨g, hg⟩ := hm
    replace hg : μ g = _ := hg
    have hg0 : Ideal.Quotient.mk (𝒞.idealMvPolynomial_14 u ω) g = 0 := by
      apply hinj
      rw [map_zero, ← hCardEqLeMulOfPosLeft, hg, map_mul, hz, mul_zero]
    refine ⟨μ e * ((1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.subalgebraInProof_17 B h) ^ m, ?_, ?_⟩
    · change φ (μ e * _) ≠ 0
      rw [map_mul, map_pow, hCardEqLeMulOfPosLeft, hφ, map_one, map_one, one_mul, hL]
      exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr he) (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hh))
    · rw [mul_assoc, ← hg, ← map_mul]
      exact RingHom.mem_ker.mp (hMvPolynomialIdentity_16 (hkill g (Ideal.Quotient.eq_zero_iff_mem.mp hg0)))
  · change algebraMap B L b = φ (1 ⊗ₜ b)
    rw [hφ, map_one, map_one, one_mul]

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem isWeightedHomogeneousEqC {d : ℕ} {c : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.idealMvPolynomial_14 u ω}
    (hc : c ∈ submoduleInProof_509 (weightedHomogeneousSubmodule k 𝒞.expBound) (𝒞.idealMvPolynomial_14 u ω) d) :
    ∃ G, G.IsWeightedHomogeneous 𝒞.expBound d ∧ Ideal.Quotient.mkₐ k (𝒞.idealMvPolynomial_14 u ω) G = c := by
  obtain ⟨G, hG, hCoeffMemSubring⟩ := Submodule.mem_map.mp hc
  exact ⟨G, hG, hCoeffMemSubring⟩

end Cone

variable {g M : ℕ}

namespace ConeConeFrameData

variable (T : ConeConeFrameData g M)

theorem surjectiveEqCone {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) {F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g}
    (hF : T.AddSubmonoidIsOpenIsOpenAnalyticOn N F) : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.NumberFieldFinrankCondition k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.idealMvPolynomial_14 T.root ω ∧
        (∀ G, ρ.red (T.cone.zMod_22 G) = π (map (Int.castRingHom k) G)) ∧
        ∀ d, ∀ c ∈ ρ.grade d, ∃ G, G.IsWeightedHomogeneous T.cone.expBound d ∧ π G = c := by
  classical
  have key := fun (i : F.Open) (a c : F.carrierInProof_3) =>
    submonoidNeAlgebraMap_2 (K := SubalgebraOpensCarrier g) (F.den i) F.valueNeZero_16 a c
      (hR := by convert (inferInstance : Algebra.FiniteType ℤ T.cone.subalgebraInProof_17); exact Subsingleton.elim _ _)
  choose n hn0Impl hn using key
  refine ⟨N * F.supportLeLog * ∏ i, ∏ a, ∏ c, n i a c, fun p hp hpp k _ _ ω hω => ?_⟩
  have hpos : 0 < N * F.supportLeLog * ∏ i, ∏ a, ∏ c, n i a c :=
    Nat.mul_pos (Nat.mul_pos hN hF.hValuePos_21) (Finset.prod_pos fun i _ => Finset.prod_pos fun a _ =>
      Finset.prod_pos fun c _ => hn0Impl i a c)
  have hcast : ((N * F.supportLeLog * ∏ i, ∏ a, ∏ c, n i a c : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [Nat.cast_mul, Nat.cast_prod, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_or, not_exists] at hcast
  obtain ⟨⟨integerInProof_15, hUnivGtGood⟩, hnk⟩ := hcast
  have hCharPIdentity_2 : ¬p ∣ T.N₀ := fun h => integerInProof_15 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp hCharPIdentity_2 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.primeCastRingHom p hp hCharPIdentity_2).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have oneLeExpExp : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, hkill⟩ := T.cone.idealNeMvPolynomial T.hPolynomialMemCone hsep oneLeExpExp
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.expBound) := weightedGradedAlgebra k T.cone.expBound
  have hJImpl := T.cone.isHomogeneousWeightedHomogeneous ω T.rootIsWeightedHomogeneous
  have hden : ∀ i, T.cone.mvPolynomialDen T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, ConeConeFrameData.polynomialMvPolynomial_5, Cone.zModEqAlgebraMap]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr integerInProof_15)
      fun h => hch _ (T.hConeNotMem _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.idealMvPolynomial_14 T.root ω
    red := T.cone.mvPolynomialDen T.root ω
    grade := submoduleInProof_509 (weightedHomogeneousSubmodule k T.cone.expBound) (T.cone.idealMvPolynomial_14 T.root ω)
    submoduleIdentity := gradedAlgebraSubmodule _ _ hJImpl
    hAdjoinEqTop := ?adjoin
    hRedMemGrade := ?hGt_37
    hValueNeZero_8 := hUnivGtGood
    hRedNeZero_2 := hden
    hRedNeZero := ?jacobian
    qMemAlgebraMap := ?qMemAlgebraMap
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun G => rfl, fun d c hc => T.cone.isWeightedHomogeneousEqC hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.zMod_22 (X v), by
        rw [Cone.zModEqIdeal, MvPolynomial.map_X]⟩)
  case hGt_37 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.isWeightedHomogeneousEqR hF.hScaleEqPow_2 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvPolynomialIsWeightedHomogeneous _ hG))
  case jacobian =>
    intro f
    rw [hF.mulEqDerivative, Cone.zModEqIdeal]
    exact fun h => hW _ (hF.zMod_40 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case qMemAlgebraMap =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.idealMvPolynomial_14 T.root ω)
        (N : k)) := (IsUnit.mk0 _ integerInProof_15).map _
    obtain ⟨a, ha⟩ := hxy (hF.hOpenEquiv.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.hOpenEquiv.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, ConeConeFrameData.polynomialMvPolynomial_5, Cone.zModEqAlgebraMap, mul_pow,
      mul_assoc] at ha hb
    have hSequenceIdentity := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have hSequenceIdentity_2 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hSequenceIdentity.2).1
    exact vDvdU (fun h => hch T.k₁ (T.hConeNotMem _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) hSequenceIdentity_2 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : localizationAwayMap (SubalgebraOpensCarrier g) (F.den i), ∃ (m : ℕ) (r : T.cone.subalgebraInProof_17),
        algebraMap T.cone.subalgebraInProof_17 _ (F.den i) ^ m * b = algebraMap T.cone.subalgebraInProof_17 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := algebraMapIdentity_248
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.isLocalizationEqAlgebraMap he hkill (F.den i) hB (hden i) L hL
    exact hn i a c k L S (hnk i a c) hcomp

end ConeConeFrameData

end Arithmetic.AbelianHeights
