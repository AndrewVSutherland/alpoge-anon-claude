module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsoToF
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResResSub
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSubBound
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.HcomplClosedTheory
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)

theorem powDvdMatrix_2 {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ idealMemAdjoin ω (a • (1 : Matrix κ κ O)) k i - idealMemAdjoin ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [idealMemAdjoin, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem botIdentity_36 {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    subInProof_36 T ω (0 : O) S = ⊥ := by
  have e : idealMemAdjoin ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [idealMemAdjoin]
  simp only [subInProof_36, subInProof_33, e, SubmoduleSystem.Sub.matrixEqBot]

theorem mulIdentity_550 {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω a (subInProof_36 T ω b S) = subInProof_36 T ω (a * b) S := by
  classical
  have e : idealMemAdjoin ω (a • (1 : Matrix κ κ O)) * idealMemAdjoin ω (b • (1 : Matrix κ κ O)) =
      idealMemAdjoin ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← polynomialIdentity_5, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [subInProof_36, subInProof_33, SubmoduleSystem.Sub.hIdentity, e]

theorem padicValIntEqN (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem leSupLeftSubmoduleSystemLe {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hvImpl : SubCondition T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a (v κ) ≤ T.scale N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ subInProof_36 T ω (η N) (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D)) := by
    rw [← ((hvImpl κ).2 N)]; exact le_sup_left
  refine (SubmoduleSystem.Sub.monoIdentity _ h1).trans ?_
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  change subInProof_36 T ω a (subInProof_36 T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [mulIdentity_550]
  refine sup_le ?_ (StrictSupLeSupRightTheory.supEqRightSubmoduleSystemLe (T := T) (N : ℝ) (idealMemAdjoin ω (a • (1 : Matrix κ κ O))))
  have h2 := PadicValIntPureTheory.padicValIntBound (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := idealMemAdjoin ω ((a * η N) • (1 : Matrix κ κ O))) (t' := idealMemAdjoin ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => powDvdMatrix_2 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValIntEqN] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := botIdentity_36 T ω (T.o.pow (κ × D))
  simp only [subInProof_36, subInProof_33] at h3
  rw [h3]
  exact bot_le

theorem relIdentity_89 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O}
    (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : SubCondition_2 T ω B)
    (isOpenInProof_33 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (idealMemAdjoin ω (ε 1 • t))) (T.scale 1 (T.o.pow (κ' × D))) =
      T.rel (subInProof_33 T ω t (B ⊓ u κ)) (T.scale 1 (u κ')) := by
  classical
  have hε' : IdealSpanCondition_2 (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have hNeInProof : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using hSubMemPow 1
  have hSubMemIdentity : ε 1 ∉ 𝔓 := fun hm => hNeInProof (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have hZeroMemDistinct : ε 1 ≠ 0 := fun h0 => hSubMemIdentity (h0 ▸ 𝔓.zero_mem)
  have hv0Impl : val (ε 1) = 0 := by
    by_contra hvImpl
    exact hSubMemIdentity (by simpa using (hvalImpl _ hZeroMemDistinct 1).2 (Nat.one_le_iff_ne_zero.2 hvImpl))
  have hupImpl := subCondition T ω hT hε hu (κ := κ)
  have hvp := subCondition T ω hT hε hu (κ := κ')
  have hcompl := botIdentity_9 T ω hT hε hu hu' (κ := κ')
  have hBuImpl : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB hupImpl.1.1
  have hs : subInProof_36 T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [powNeZeroPropEq T ω hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 hu (B ⊓ u κ) hBuImpl (leInfSubmoduleSystem hBs hupImpl.2) 0
      (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hupImpl.1.1]; exact inf_le_right) (ε 1) hZeroMemDistinct, hv0Impl, Nat.cast_zero,
      ClosedSubmoduleSystem.sIdentity hBuImpl]
  have hX1 : (B ⊓ u κ).map (idealMemAdjoin ω (ε 1 • t)) = subInProof_33 T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, polynomialIdentity_5, ← SubmoduleSystem.Sub.hIdentity]
    change subInProof_33 T ω t (subInProof_36 T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have hHcompl_2 : subInProof_33 T ω t (B ⊓ u κ) ≤ u κ' :=
    (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (isPrimeLe T ω hT hε hu t)
  have hHcompl_3 : (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ≤ u' κ' :=
    (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (isPrimeLe T ω hT hε' hu' (ε 1 • t))
  have hByIdentity_195 : (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ≤ T.scale 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, polynomialIdentity_5, ← SubmoduleSystem.Sub.hIdentity]
    refine (SubmoduleSystem.Sub.monoIdentity _ ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans
      (isPrimeLe T ω hT hε' hu' t))).trans ?_
    have hprodImpl : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := leSupLeftSubmoduleSystemLe T ω (κ := κ') hT hu' (ε 1) 1 hprodImpl
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (idealMemAdjoin ω (ε 1 • t)) = subInProof_33 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) := by
    conv_lhs => rw [coeffEqSupport_2 T ω hT hε hu hu' B hB hBs isOpenInProof_33]
    rw [SubmoduleSystem.Sub.subDirectSumSubmodules, hX1]
  have hAevalEqMvPolynomial_2 : B.map (idealMemAdjoin ω (ε 1 • t)) ∈ T.C (κ' × D) := T.map_mem_C _ B hB
  have hXs : SubCondition_2 T ω (B.map (idealMemAdjoin ω (ε 1 • t))) := matrixSmulMul (ε 1 • t) hBs
  have hPrimrecSuccEqZero_3 : B.map (idealMemAdjoin ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (SubmoduleSystem.Sub.monoIdentity _ isOpenInProof_33).trans (submoduleSystemSubLe_3 _)
  have hMvPolynomialIdentity_4 : T.scale 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.scale_mem_C 1 _ ClosedSubmoduleSystem.hSSIdentityMem
  have hPs : SubCondition_2 T ω (T.scale 1 (T.o.pow (κ' × D))) := fun a =>
    StrictSupLeSupRightTheory.supEqRightSubmoduleSystemLe (T := T) 1 _
  have hXDistinct : T.scale 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.scale_le 1 zero_le_one _ ClosedSubmoduleSystem.hSSIdentityMem
  have hm1 : (subInProof_33 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t))) ⊓ u κ' = subInProof_33 T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ hHcompl_2]
    have e : (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans hHcompl_3)
    rw [e, sup_bot_eq]
  have hm2Impl : (subInProof_33 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hHcompl_3]
    have e : subInProof_33 T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans hHcompl_2) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.scale 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.scale 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have hzeroImpl : T.rel ((B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t))) (T.scale 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ≤ T.scale 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf hByIdentity_195 hHcompl_3
    rw [RelAddEdistTheory.relIdentity_3 _ (show (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ⊓ (T.scale 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (idealMemAdjoin ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      RelAddEdistTheory.relEqZero_2]
  rw [relIdentity_20 T ω hT hε hu hu' _ _ hAevalEqMvPolynomial_2 hXs hPrimrecSuccEqZero_3 hMvPolynomialIdentity_4 hPs hXDistinct, hX, hm1, hm2Impl, hp1, hzeroImpl, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : valuationSubringInProof L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl p.1.P).T h.ω p.1.P p.1.isPrimeIffEval u f)

theorem grpOverEqLogIdeal (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.localRank ((h.A.realize p.1.P (h.e κ S)).map (idealMemAdjoin h.ω (ε 1 • t))) =
      (f : ℝ) * logIdeal_4.T'.localRank (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) := by
  classical
  haveI : p.1.isPrimeIffEval.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.SubmoduleSystemSubCondition p.1.P := h.extInProof_29 p.1.P
  have hJImpl := Ext.logIdealEqGrpOver h p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S
  have hBLtP := (h.A.isPure_and_localRank_eq_rank p.1.P (h.e κ S)).1
  have hBs := h.grpOver_3 p.1.P S
  have hRHSImpl : (f : ℝ) * logIdeal_4.T'.localRank (logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t)) =
      ((h.A.pl p.1.P).T.rel (subInProof_33 (h.A.pl p.1.P).T h.ω t (h.A.realize p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.scale 1 (u κ'))).toReal := by
    rw [ClosedSubmoduleSystem.localRank, ← hJImpl, ← logIdeal_4.matrixSub_4, ← logIdeal_4.carrierInProof_7 κ', ← logIdeal_4.powMemMul_3 1 (logIdeal_4.T'.o.pow κ') ClosedSubmoduleSystem.hSSIdentityMem, logIdeal_4.hRelIdentity_3,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hRHSImpl, ClosedSubmoduleSystem.localRank]
  congr 1
  exact relIdentity_89 (h.A.pl p.1.P).T h.ω hT hε p.1.isPrimeIffEval logIdeal_4.val logIdeal_4.algebraMapInProof_8 logIdeal_4.hOneIdentity_6 hSubMemPow hε0 hu hu' t _
    hBLtP.1 hBs hBLtP.2.1

end ZeroFreeHalfPlane.Field.HcomplClosedTheory
