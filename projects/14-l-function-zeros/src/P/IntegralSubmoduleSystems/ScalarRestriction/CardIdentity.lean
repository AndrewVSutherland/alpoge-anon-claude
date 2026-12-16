module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSub
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2
public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
public import P.IntegralSubmoduleSystems.ScalarRestriction.MatrixEqNorm
public import P.IntegralSubmoduleSystems.ScalarRestriction.PadicValIntEqF

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem cardIdentity_106 [IsDedekindDomain O] {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hdetImpl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.localRank (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : IdealSpanCondition_2 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := existsSubCondition T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (hvalImpl _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (hvalImpl _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with mvPowerSeriesSlice
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (hSubMemPow 2)
  have ha1Impl : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [mvPowerSeriesSlice]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have ha2Impl : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [mvPowerSeriesSlice]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (hSubMemPow 2)))
  have ha' : ∀ idealInProof_68 : Ideal O, idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68 := by
    intro idealInProof_68 hpInProof_2 hP' hNeInProof h
    have h2 : ε 2 ∈ idealInProof_68 := Ideal.pow_le_self two_ne_zero (hε0 2 idealInProof_68 hpInProof_2 hP' hNeInProof)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [mvPowerSeriesSlice]; ring
    exact hpInProof_2.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ idealInProof_68.sub_mem h (idealInProof_68.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => ha2Impl (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (hvalImpl a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => ha2Impl ((hvalImpl a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have hmemImpl : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := subCondition T ω hT hε hu (κ := κ)
  have hHuIdentity_6 := subCondition T ω hT hε' hu' (κ := κ)
  have hA : subInProof_36 T ω a (u κ) = T.scale 1 (u κ) := by
    have h := powNeZeroPropEq T ω hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : subInProof_36 T ω a (u' κ) = u' κ :=
    sIdentity_34 T ω hT hε 𝔓 hSubMemPow hε0 hu' (u' κ) hmemImpl hHuIdentity_6.2 0
      (le_of_eq (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hmemImpl])) a ha'
  obtain ⟨hsup, hinf⟩ := botIdentity_9 T ω hT hε hu hu' (κ := κ)
  have hle1 : T.scale 1 (u κ) ≤ u κ := T.scale_le 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (idealMemAdjoin ω (a • (1 : Matrix κ κ O))) = T.scale 1 (u κ) ⊔ u' κ := by
    rw [← hsup, SubmoduleSystem.Sub.subDirectSumSubmodules]
    exact congrArg₂ (· ⊔ ·) hA hB
  have hCutEqMin : u κ ⊓ (T.scale 1 (u κ) ⊔ u' κ) = T.scale 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ hle1, inf_comm, hinf, sup_bot_eq]
  have hRelEqRelBound : T.rel (u κ) (T.scale 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.scale 1 (u κ) ⊔ u' κ) :=
    RelAddEdistTheory.relIdentity_3 _ ((hpu.1.2.2 1 zero_le_one).trans hCutEqMin.symm)
  have hIntermediateFieldEqFinrank : T.rel (T.o.pow (κ × D)) (T.scale 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.scale 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.scale 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 hle1, hsup]
    rw [e, RelAddEdistTheory.relIdentity]
  have hvImpl := ExistsPrimeAddOrderOfDvdCardAbsTheory.padicValIntEqF_2 ω P 𝔓 f hcard a ha1Impl ha2Impl ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at hvImpl; omega
  have hd := ExistsPrimeAddOrderOfDvdCardAbsTheory.matrixEqNorm_4 ω (κ := κ) a
  have hd0Impl : (idealMemAdjoin ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have hValuationPolynomial : padicValInt P (idealMemAdjoin ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at hvImpl
    rw [hvImpl]
  have key := hdetImpl (idealMemAdjoin ω (a • (1 : Matrix κ κ O))) hd0Impl
  rw [hao, hIntermediateFieldEqFinrank, hValuationPolynomial] at key
  unfold ClosedSubmoduleSystem.localRank
  rw [hRelEqRelBound, key, ENNReal.toReal_natCast]
  push_cast
  ring

end ZeroFreeHalfPlane.Field
