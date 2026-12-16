import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace hwHB

theorem submoduleEqLinearMap {K K' : Type} [Field K] [Field K'] [Algebra K K'] {n : ℕ} {f : K} {w : K'}
    (hn : 0 < n) (h : AlgebraMapFinrankCondition n f w) : ∃ B : Basis (Fin n) K K', ∀ i, B i = w ^ (i : ℕ) := by
  have hint : IsIntegral K w := ⟨X ^ n - C f, monic_X_pow_sub_C f hn.ne', by simp [h.1]⟩
  let pb := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq h.2.1).trans IntermediateField.topEquiv)
  have hgen : pb.gen = w := by simp [pb]
  have hdim : pb.dim = n := by rw [← pb.finrank, h.2.2]
  exact ⟨pb.basis.reindex (finCongr hdim), fun i => by simp [hgen]⟩

theorem finrankIdentity_92 {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K]
    [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (x : K) :
    finrank k⟮algebraMap K K' x⟯ K' = finrank k⟮x⟯ K * finrank K K' := by
  have hmapImpl : (k⟮x⟯).map (IsScalarTower.toAlgHom k K K') = k⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv
    (((k⟮x⟯).equivMap (IsScalarTower.toAlgHom k K K')).trans
      (IntermediateField.equivOfEq hmapImpl)).toRingEquiv
    (RingEquiv.refl K') (by ext; rfl)).symm

theorem aevalIdentity_722 {R F F' : Type} [CommRing R] [Field F] [Field F'] [Algebra F F']
    (f : R) {n : ℕ} (σ : R →+* F) (z : F') (hz : z ^ n = algebraMap F F' (σ f))
    (p : R[X]) : aeval z (p.map σ) = aeval z ((p %ₘ (X ^ n - C f)).map σ) := by
  conv_lhs => rw [← modByMonic_add_div p (X ^ n - C f)]
  simp [Polynomial.map_add, Polynomial.map_mul, hz]

theorem natDegreeLtN_2 {R F : Type} [CommRing R] [Nontrivial R] [Field F] (f : R)
    {n : ℕ} (hn : 0 < n) (σ : R →+* F) (p : R[X]) :
    ((p %ₘ (X ^ n - C f)).map σ).natDegree < n := by
  refine lt_of_le_of_lt natDegree_map_le ?_
  by_cases hr : p %ₘ (X ^ n - C f) = 0
  · simp [hr, hn]
  · rw [natDegree_lt_iff_degree_lt hr]
    simpa [degree_X_pow_sub_C hn] using degree_modByMonic_lt p (monic_X_pow_sub_C f hn.ne')

theorem aevalEqCoeff_22 {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) : aeval z P = ∑ i : Fin n, P.coeff i • B i := by
  rw [aeval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • z ^ i)]
  simp [hB]

theorem reprEqCoeff_4 {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) (i : Fin n) : B.repr (aeval z P) i = P.coeff i := by
  rw [aevalEqCoeff_22 B hB P hP, B.repr_sum_self]

section lattice

variable {K K' L L' : Type} [Field K] [Field K'] [Algebra K K'] [Field L] [Field L'] [Algebra L L']
  {n : ℕ} (V : ValuationSubring K) (B : Basis (Fin n) K K')

def iffLinearIndependentSubmodule : Set K' := {x | ∀ i, B.repr x i ∈ V}

theorem reprEqCoeff_3 (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) (i : Fin n) :
    B.repr (algebraMap K K' d) i = (C d).coeff i := by
  simpa using reprEqCoeff_4 B hB (C d) (by simpa using hn) i

theorem algebraMapIff_32 (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) :
    algebraMap K K' d ∈ iffLinearIndependentSubmodule V B ↔ d ∈ V := by
  constructor
  · intro h
    simpa [reprEqCoeff_3 B hn hB] using h ⟨0, hn⟩
  · intro hd i
    rw [reprEqCoeff_3 B hn hB, coeff_C]
    split_ifs
    exacts [hd, V.zero_mem]

theorem reprEqCoeff_2 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) (i : Fin n) :
    B.repr (aeval w (p.map (algebraMap V K))) i = ((p %ₘ (X ^ n - C f)).coeff i : K) := by
  rw [aevalIdentity_722 f (algebraMap V K) w hw p,
    reprEqCoeff_4 B hB _ (natDegreeLtN_2 f hn _ p), coeff_map]
  rfl

theorem aevalMembership_19 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) : aeval w (p.map (algebraMap V K)) ∈ iffLinearIndependentSubmodule V B :=
  fun i => by
    rw [reprEqCoeff_2 V B f hn hB hw p i]
    exact SetLike.coe_mem _

theorem aevalEqX_2 {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) {x : K'}
    (hx : x ∈ iffLinearIndependentSubmodule V B) : ∃ p : V[X], aeval w (p.map (algebraMap V K)) = x := by
  refine ⟨∑ i : Fin n, C (⟨B.repr x i, hx i⟩ : V) * X ^ (i : ℕ), ?_⟩
  conv_rhs => rw [← B.sum_repr x]
  simp [Polynomial.map_sum, hB, Algebra.smul_def]

theorem mulMembership_66 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) {x y : K'} (hx : x ∈ iffLinearIndependentSubmodule V B) (hy : y ∈ iffLinearIndependentSubmodule V B) :
    x * y ∈ iffLinearIndependentSubmodule V B := by
  obtain ⟨p, rfl⟩ := aevalEqX_2 V B hB hx
  obtain ⟨q, rfl⟩ := aevalEqX_2 V B hB hy
  rw [← map_mul, ← Polynomial.map_mul]
  exact aevalMembership_19 V B f hn hB hw _

variable (ρ : V →+* L) (B' : Basis (Fin n) L L')

def reduce (x : K') (hx : x ∈ iffLinearIndependentSubmodule V B) : L' := ∑ i, ρ ⟨B.repr x i, hx i⟩ • B' i

theorem reduceEqAeval (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (p : V[X]) {x : K'} (hx : x ∈ iffLinearIndependentSubmodule V B)
    (he : aeval w (p.map (algebraMap V K)) = x) : reduce V B ρ B' x hx = aeval w' (p.map ρ) := by
  subst he
  have hc : ∀ i, (⟨B.repr (aeval w (p.map (algebraMap V K))) i, hx i⟩ : V) =
      (p %ₘ (X ^ n - C f)).coeff i := fun i => Subtype.ext (reprEqCoeff_2 V B f hn hB hw p i)
  simp only [reduce, hc]
  rw [aevalIdentity_722 f ρ w' hw' p,
    aevalEqCoeff_22 B' hB' _ (natDegreeLtN_2 f hn ρ p)]
  simp [coeff_map]

theorem reduceIdentity (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ iffLinearIndependentSubmodule V B)
    (hy : y ∈ iffLinearIndependentSubmodule V B) (hxy : x * y ∈ iffLinearIndependentSubmodule V B) :
    reduce V B ρ B' (x * y) hxy = reduce V B ρ B' x hx * reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := aevalEqX_2 V B hB hx
  obtain ⟨q, hq⟩ := aevalEqX_2 V B hB hy
  rw [reduceEqAeval V B ρ B' f hn hB hB' hw hw' p hx hp, reduceEqAeval V B ρ B' f hn hB hB' hw hw' q hy hq,
    reduceEqAeval V B ρ B' f hn hB hB' hw hw' (p * q) hxy (by simp [hp, hq])]
  simp

theorem reduceIdentity_4 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ iffLinearIndependentSubmodule V B)
    (hy : y ∈ iffLinearIndependentSubmodule V B) (hxy : x + y ∈ iffLinearIndependentSubmodule V B) :
    reduce V B ρ B' (x + y) hxy = reduce V B ρ B' x hx + reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := aevalEqX_2 V B hB hx
  obtain ⟨q, hq⟩ := aevalEqX_2 V B hB hy
  rw [reduceEqAeval V B ρ B' f hn hB hB' hw hw' p hx hp, reduceEqAeval V B ρ B' f hn hB hB' hw hw' q hy hq,
    reduceEqAeval V B ρ B' f hn hB hB' hw hw' (p + q) hxy (by simp [hp, hq])]
  simp

theorem reduceEqHahnSeries (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (d : K) (hd : d ∈ V)
    (h : algebraMap K K' d ∈ iffLinearIndependentSubmodule V B) :
    reduce V B ρ B' (algebraMap K K' d) h = algebraMap L L' (ρ ⟨d, hd⟩) := by
  rw [reduceEqAeval V B ρ B' f hn hB hB' hw hw' (C ⟨d, hd⟩) h (by simp)]
  simp

theorem reduceNeZero_2 {u : K'} (hu : u ∈ iffLinearIndependentSubmodule V B) (i₀ : Fin n) (h1 : B.repr u i₀ = 1) :
    reduce V B ρ B' u hu ≠ 0 := by
  intro h0
  have h2 := congrArg (fun y => B'.repr y i₀) h0
  simp only [reduce, B'.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  have h3 : (⟨B.repr u i₀, hu i₀⟩ : V) = 1 := Subtype.ext h1
  rw [h3, map_one] at h2
  exact one_ne_zero h2

theorem mvPolynomialDistinct_5 (hn : 0 < n) {x : K'} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ (u : K') (hu : u ∈ iffLinearIndependentSubmodule V B), x = algebraMap K K' c * u ∧
      reduce V B ρ B' u hu ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (B.repr x i)) Finset.univ_nonempty
  have hc : B.repr x i₀ ≠ 0 := by
    intro hc0
    apply hx
    have hz : ∀ i, B.repr x i = 0 := fun i => by
      have h := hi₀ i (Finset.mem_univ _)
      rw [hc0, map_zero] at h
      exact (Valuation.zero_iff _).mp (le_antisymm h zero_le)
    rw [← B.sum_repr x]
    simp [hz]
  have hvImpl : V.valuation (B.repr x i₀) ≠ 0 := by simpa using hc
  have hrepr : ∀ i, B.repr (algebraMap K K' (B.repr x i₀)⁻¹ * x) i =
      (B.repr x i₀)⁻¹ * B.repr x i := fun i => by
    rw [← Algebra.smul_def, map_smul]
    rfl
  have hmem : algebraMap K K' (B.repr x i₀)⁻¹ * x ∈ iffLinearIndependentSubmodule V B := fun i => by
    rw [hrepr, ← V.valuation_le_one_iff, map_mul, map_inv₀]
    calc (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i)
        ≤ (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i₀) := by
          gcongr
          exact hi₀ i (Finset.mem_univ _)
      _ = 1 := inv_mul_cancel₀ hvImpl
  refine ⟨B.repr x i₀, hc, _, hmem, ?_, reduceNeZero_2 V B ρ B' hmem i₀ ?_⟩
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  · rw [hrepr, inv_mul_cancel₀ hc]

theorem vMembership_34 (hρ : Function.Surjective ρ) {d : K} (hd : d ∈ V)
    (h : ρ ⟨d, hd⟩ ≠ 0) : d⁻¹ ∈ V := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hunit : IsUnit (⟨d, hd⟩ : V) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hmax]
    simpa [RingHom.mem_ker] using h
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  have hDistStrictBound : d * (z : K) = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right hDistStrictBound]
  exact z.2

theorem reduceInvNeZeroMem (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) {u : K'}
    (hu : u ∈ iffLinearIndependentSubmodule V B) (hr : reduce V B ρ B' u hu ≠ 0) : u⁻¹ ∈ iffLinearIndependentSubmodule V B := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hr
    have h0 : ∀ h : (0 : K) ∈ V, (⟨0, h⟩ : V) = 0 := fun _ => rfl
    simp [reduce, h0]
  obtain ⟨c, hc, v, hvImpl, hinv, hrv⟩ := mvPolynomialDistinct_5 V B ρ B' hn (inv_ne_zero hu0)
  have huv : u * v = algebraMap K K' c⁻¹ := by
    have hc' : algebraMap K K' c ≠ 0 := by simpa using hc
    rw [map_inv₀]
    field_simp
    calc u * v * algebraMap K K' c = u * (algebraMap K K' c * v) := by ring
      _ = 1 := by rw [← hinv, mul_inv_cancel₀ hu0]
  have hmul := mulMembership_66 V B f hn hB hw hu hvImpl
  have hred : reduce V B ρ B' (u * v) hmul ≠ 0 := by
    rw [reduceIdentity V B ρ B' f hn hB hB' hw hw' hu hvImpl hmul]
    exact mul_ne_zero hr hrv
  have hd : c⁻¹ ∈ V := (algebraMapIff_32 V B hn hB _).1 (huv ▸ hmul)
  have hcVImpl : c ∈ V := by
    have h := vMembership_34 V ρ hρ hd ?_
    · simpa using h
    · intro h0
      apply hred
      have e : reduce V B ρ B' (u * v) hmul = reduce V B ρ B' (algebraMap K K' c⁻¹)
          ((algebraMapIff_32 V B hn hB _).2 hd) := by
        congr 1
      rw [e, reduceEqHahnSeries V B ρ B' f hn hB hB' hw hw' _ hd, h0, map_zero]
  rw [hinv]
  exact mulMembership_66 V B f hn hB hw ((algebraMapIff_32 V B hn hB c).2 hcVImpl) hvImpl

theorem xMembership_57 (f : V) (hn : 0 < n) {w : K'} {w' : L'}
    (hB : ∀ i, B i = w ^ (i : ℕ)) (hB' : ∀ i, B' i = w' ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (hw' : w' ^ n = algebraMap L L' (ρ f))
    (hρ : Function.Surjective ρ) (x : K') : x ∈ iffLinearIndependentSubmodule V B ∨ x⁻¹ ∈ iffLinearIndependentSubmodule V B := by
  by_cases hx : x = 0
  · left
    intro i
    simp [hx]
  obtain ⟨c, hc, u, hu, rfl, hr⟩ := mvPolynomialDistinct_5 V B ρ B' hn hx
  rcases V.mem_or_inv_mem c with h | h
  · exact Or.inl (mulMembership_66 V B f hn hB hw ((algebraMapIff_32 V B hn hB c).2 h) hu)
  · right
    rw [mul_inv, ← map_inv₀]
    exact mulMembership_66 V B f hn hB hw ((algebraMapIff_32 V B hn hB _).2 h)
      (reduceInvNeZeroMem V B ρ B' f hn hB hB' hw hw' hρ hu hr)

theorem surjectiveReduce (hρ : Function.Surjective ρ) (y : L') :
    ∃ (x : K') (hx : x ∈ iffLinearIndependentSubmodule V B), reduce V B ρ B' x hx = y := by
  choose a ha using fun i => hρ (B'.repr y i)
  refine ⟨∑ i, (a i : K) • B i, fun i => ?_, ?_⟩
  · rw [B.repr_sum_self]
    exact (a i).2
  · have h : ∀ i (h : B.repr (∑ j, (a j : K) • B j) i ∈ V),
        (⟨B.repr (∑ j, (a j : K) • B j) i, h⟩ : V) = a i :=
      fun i h => Subtype.ext (by
        show B.repr (∑ j, (a j : K) • B j) i = a i
        rw [B.repr_sum_self])
    simp only [reduce, h, ha]
    exact B'.sum_repr y

def valuationSubringInProof_29 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) : ValuationSubring K' where
  carrier := iffLinearIndependentSubmodule V B
  mul_mem' hx hy := mulMembership_66 V B f hn hB hw hx hy
  one_mem' := by
    rw [← map_one (algebraMap K K')]
    exact (algebraMapIff_32 V B hn hB 1).2 (one_mem V)
  add_mem' hx hy i := by simpa using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa using neg_mem (hx i)
  mem_or_inv_mem' := xMembership_57 V B ρ B' f hn hB hB' hw hw' hρ

def valuationSubringHB (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) :
    valuationSubringInProof_29 V B ρ B' f hn hB hB' hw hw' hρ →+* L' where
  toFun x := reduce V B ρ B' x.1 x.2
  map_one' := by
    exact (reduceEqAeval V B ρ B' f hn hB hB' hw hw' 1 _ (by simp)).trans (by simp)
  map_mul' x y := reduceIdentity V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x * y).2
  map_zero' := by
    exact (reduceEqAeval V B ρ B' f hn hB hB' hw hw' 0 _ (by simp)).trans (by simp)
  map_add' x y := reduceIdentity_4 V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x + y).2

end lattice

end hwHB

theorem hwHB : AbsoluteValueValuationSubring := by
  intro k K K' _ _ _ _ _ _ _ κ L L' _ _ _ _ _ _ _ v V ρ φ f g n w w' hn hred hw hw' hgen
  obtain ⟨B, hB⟩ := hwHB.submoduleEqLinearMap hn hw
  obtain ⟨B', hB'⟩ := hwHB.submoduleEqLinearMap hn hw'
  obtain ⟨hvImpl, hρ, hconst, hφ, hfin⟩ := hred
  let V' := hwHB.valuationSubringInProof_29 V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  let ρ' := hwHB.valuationSubringHB V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  have hmem : ∀ d : K, algebraMap K K' d ∈ V' ↔ d ∈ V :=
    hwHB.algebraMapIff_32 V B hn hB
  have hred : ∀ (d : K) (hd : d ∈ V),
      ρ' ⟨algebraMap K K' d, (hmem d).2 hd⟩ = algebraMap L L' (ρ ⟨d, hd⟩) :=
    fun d hd => hwHB.reduceEqHahnSeries V B ρ B' f hn hB hB' hw.1 hw'.1 d hd _
  refine ⟨V', κ, L', inferInstance, inferInstance, inferInstance, ρ',
    ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩, ?_, ?_, ?_, hgen, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply k K K', hmem, hvImpl]
  · intro y
    obtain ⟨x, hx, hxy⟩ := hwHB.surjectiveReduce V B ρ B' hρ y
    exact ⟨⟨x, hx⟩, hxy⟩
  · ext y
    simp only [SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      have hd : algebraMap k K a ∈ V := by
        rw [← hmem, ← IsScalarTower.algebraMap_apply, ha]
        exact x.2
      have hx : x = ⟨algebraMap K K' (algebraMap k K a), (hmem _).2 hd⟩ :=
        Subtype.ext (by
          show x.1 = algebraMap K K' (algebraMap k K a)
          rw [← ha]
          exact IsScalarTower.algebraMap_apply k K K' a)
      have hS : ρ ⟨_, hd⟩ ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := ⟨⟨_, hd⟩, ⟨a, rfl⟩, rfl⟩
      rw [hconst] at hS
      obtain ⟨c, hc⟩ := hS
      refine ⟨c, ?_⟩
      rw [hx, hred _ hd, ← hc, ← IsScalarTower.algebraMap_apply]
    · rintro ⟨c, rfl⟩
      have hS : algebraMap κ L c ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := by
        rw [hconst]
        exact ⟨c, rfl⟩
      obtain ⟨z, ⟨a, ha⟩, hz⟩ := hS
      refine ⟨⟨algebraMap K K' z.1, (hmem _).2 z.2⟩, ⟨a, ?_⟩, ?_⟩
      · rw [IsScalarTower.algebraMap_apply k K K', ha]
      · have hz' : ρ ⟨z.1, z.2⟩ = algebraMap κ L c := hz
        rw [hred z.1 z.2, hz', ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, hc⟩
    apply hφ
    refine ⟨c, (algebraMap L L').injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hc]
    exact hred φ.1 φ.2
  · have hφ' : ρ' ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩ = algebraMap L L' (ρ φ) := hred φ.1 φ.2
    rw [hφ', hwHB.finrankIdentity_92, hwHB.finrankIdentity_92,
      hfin, hw.2.2, hw'.2.2]

end Arithmetic.MilnorWood.SharpnessExamples
