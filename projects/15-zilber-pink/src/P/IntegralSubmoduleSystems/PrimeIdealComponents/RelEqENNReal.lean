module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.LogIdealSub
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.MatrixEqPadicValInt
public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.AbsNormNeZeroIffExistsPrimeAddTheory
open ArithmeticProofFramework

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem aNotMem {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (hvalImpl : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ idealInProof_68 : Ideal (𝓞 L), idealInProof_68.IsPrime → ((P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (hvalImpl _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (hvalImpl _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (hSubMemPow 2)
  have ha2Impl : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have ha1Impl : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => ha2Impl (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, ha1Impl, ha2Impl, ?_⟩
  · have h1 := (hvalImpl _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => ha2Impl ((hvalImpl _ ha0 2).2 h)
    omega
  · intro idealInProof_68 hpInProof_2 hp' _hne hmem
    have he : ε 2 ∈ idealInProof_68 := Ideal.pow_le_self two_ne_zero (hε0 2 idealInProof_68 hpInProof_2 hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ idealInProof_68 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact idealInProof_68.add_mem (idealInProof_68.sub_mem hmem (idealInProof_68.mul_mem_left _ he)) he
    exact hpInProof_2.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem padicValIntEqF {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (ha1Impl : a ∈ 𝔓) (ha2Impl : a ∉ 𝔓 ^ 2)
    (idealInProof_73 : ∀ idealInProof_68 : Ideal (𝓞 L), idealInProof_68.IsPrime → ((P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ha1Impl)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra hNeInProof
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    have hIm : I ≤ m := le_sup_left.trans hle
    have hSubringGtMvPolynomial : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hIle : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (hIle haI)
    by_cases hMIdentity_3 : m = 𝔓
    · rw [hMIdentity_3] at hIm
      exact ha2Impl (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact idealInProof_73 m hm.isPrime hSubringGtMvPolynomial hMIdentity_3 ham
  have hIneImpl : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 hIneImpl
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, hFromSpecStalkEqContinuous⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [hFromSpecStalkEqContinuous, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hIneImpl, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : valuationSubringInProof L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl p.1.P).T h.ω p.1.P p.1.isPrimeIffEval u f)

include logIdeal_4 in
theorem relEqENNReal_25 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.realize p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.scale 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * FiniteMassSubmoduleSystem.rank S) := by
  classical
  haveI : p.1.isPrimeIffEval.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.SubmoduleSystemSubCondition p.1.P := h.extInProof_29 p.1.P
  have hε' : IdealSpanCondition_2 (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, ha1Impl, ha2Impl, idealInProof_73⟩ :=
    aNotMem (P := p.1.P) p.1.isPrimeIffEval logIdeal_4.val logIdeal_4.algebraMapInProof_8 logIdeal_4.hOneIdentity_6 ε hSubMemPow hε0
  have hnorm := padicValIntEqF (P := p.1.P) p.1.isPrimeIffEval hcard a ha0 ha1Impl ha2Impl idealInProof_73
  have hALeL : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have hUnfoldIdentity := h.matrixEqPadicValInt p.1.P S a ha0
  rw [hnorm] at hUnfoldIdentity
  unfold ArithmeticGaussianGeometry.localImageDefectENNReal at hUnfoldIdentity
  rw [← h.toFEqMatrix, Ext.toFEqAlgebraMap, h.submoduleSystemIdentity_3 S hALeL] at hUnfoldIdentity
  have hBLtP := (h.A.isPure_and_localRank_eq_rank p.1.P (h.e κ S)).1
  have hBs := h.grpOver_3 p.1.P S
  have hupImpl := subCondition (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have hNormIdentity := subCondition (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := botIdentity_9 (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.realize p.1.P (h.e κ S) = B at hUnfoldIdentity hBLtP hBs ⊢
  have hRelIdentity_7 : (h.A.pl p.1.P).T.rel B (subInProof_36 (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S) := hUnfoldIdentity
  have hSublatticeIdentity_2 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem hBLtP.1 hupImpl.1.1
  have hSublatticeIdentity : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem hBLtP.1 hNormIdentity.1.1
  have hHcompl : (h.A.pl p.1.P).T.IsPure (B ⊓ u κ) := hBLtP.degreeOfLeN hupImpl.1
  have hX : subInProof_36 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) := by
    have e := powNeZeroPropEq (h.A.pl p.1.P).T h.ω hT hε p.1.isPrimeIffEval logIdeal_4.val logIdeal_4.algebraMapInProof_8 logIdeal_4.hOneIdentity_6 hSubMemPow hε0 hu
      (B ⊓ u κ) hSublatticeIdentity_2 (leInfSubmoduleSystem hBs hupImpl.2) 0
      (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hupImpl.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : subInProof_36 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    sIdentity_34 (h.A.pl p.1.P).T h.ω hT hε p.1.isPrimeIffEval hSubMemPow hε0 hu' (B ⊓ u' κ) hSublatticeIdentity
      (leInfSubmoduleSystem hBs hNormIdentity.2) 0 (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hNormIdentity.1.1]; exact inf_le_right) a idealInProof_73
  have hsplit := coeffEqSupport_2 (h.A.pl p.1.P).T h.ω hT hε hu hu' B hBLtP.1 hBs hBLtP.2.1
  have hmapImpl : subInProof_36 (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : subInProof_36 (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        subInProof_36 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ subInProof_36 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [hmapImpl] at hRelIdentity_7
  have hPowEqBy_129 : (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.scale_le 1 zero_le_one _ hSublatticeIdentity_2
  have hHcompl_4 : (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.scale_mem_C 1 _ hSublatticeIdentity_2) hSublatticeIdentity
  have infLeRightInProof : SubCondition_2 (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← hmapImpl]
    exact matrixSmulMul _ hBs
  have hLe_115 : (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (hPowEqBy_129.trans inf_le_left) inf_le_left).trans hBLtP.2.1
  have hrel := relIdentity_20 (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ hBLtP.1 hBs hBLtP.2.1 hHcompl_4 infLeRightInProof hLe_115
  have hm1 : ((h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (hPowEqBy_129.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have hm2Impl : ((h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.scale 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (hPowEqBy_129.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, hm2Impl, RelAddEdistTheory.relEqZero_2, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.scale 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.scale 1 (B ⊓ u κ)) := by
    apply RelAddEdistTheory.relIdentity_3
    rw [inf_eq_right.2 hPowEqBy_129]
    apply le_antisymm
    · rw [← hHcompl.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((ClosedSubmoduleSystem.monotoneInProof 1 hupImpl.1.1 ClosedSubmoduleSystem.hSSIdentityMem).2 hupImpl.1.2.1)
    · exact le_inf hPowEqBy_129 ((ClosedSubmoduleSystem.monotoneInProof 1 hSublatticeIdentity_2 hupImpl.1.1).2 inf_le_right)
  rw [hcong, ← hrel, hRelIdentity_7, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end ZeroFreeHalfPlane.Field.AbsNormNeZeroIffExistsPrimeAddTheory
