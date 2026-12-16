import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.SubsetAdjoin

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

open NormalForms CoeffNsmulSingleZeroMulEqSmulTheory MvPolynomialTotalDegreeCondition_14 HSRCoeffSingleOfNeTheory

variable {L : Type} [Field L] {g : ℕ}

private theorem mvPolynomialMemA_2 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvPolynomialIdentity_281 {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, mvPolynomialMemA_2 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, mvPolynomialMemA_2 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have hvImpl : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, hvImpl]
  have hvImpl : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, hvImpl]
  rfl

private theorem fMembership_4 {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem subalgebraMembership_6 {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) : C.instMulIdentityCard b ∈ C.ring :=
  C.ring.add_mem (fMembership_4 C _) (C.ring.sum_mem fun _ _ => aMembership_4 _ _ (fMembership_4 C _))

private theorem coeffCondition_8 {R : Type} [CommRing R] {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : CoeffCondition_2 a (C.instMulIdentityCard b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, FinsumInductionImageSubsetRangeTheory.coeffIdentity_42 hC (FinsumInductionImageSubsetRangeTheory.jNotMem hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem icoIdentity_3 (C : MvPolynomialPolynomialConstBallData L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.instMulIdentityCard b, subalgebraMembership_6 C b⟩ : C.ring) = subsetAdjoin C a + ∑ j, b j • subsetAdjoin C j := by
  apply Subtype.ext
  simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, subsetAdjoin, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GenusImpl.algebraMapIdentity_7]
  exact (Algebra.smul_def _ _).symm

private theorem hahnSeriesCoeffZero {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : MvPolynomialAevalCondition_4 a b y z F) : SupportConditionAevalCondition a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem relationUnique (hS : NormedAddCommGroupInnerProduct_4) (isLocalRingResidue_5 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    (hyCImpl : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : SupportConditionAevalCondition a b y z F) :
    MvPolynomialAevalCondition_4 a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC hyCImpl hzC
  rwa [(isLocalRingResidue_5 L a b y z ha hb hab hy hz).1.unique hF (hahnSeriesCoeffZero hG)]

private theorem coeffCondition_83 {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : CoeffCondition_2 q y) (hf : CoeffCondition_2 r f) (hP : P < q + r) :
    CoeffCondition_2 (q + r) (w + y * f) := by
  have hm := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem ringHomLeIdeal [IsAlgClosed L] (hSR : CharZeroValuationSubringCondition_2) {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : CoeffCondition_2 a y.1)
    (hz : CoeffCondition_2 b z.1) {F : MvPolynomial (Fin 2) L} (hF : MvPolynomialAevalCondition_4 a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem ringHomLeIdeal_8 {C : MvPolynomialPolynomialConstBallData L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (hkerImpl : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(subsetAdjoin C a + ∑ j, τ j • subsetAdjoin C j) -
      algebraMap L C.ring (χ (subsetAdjoin C a + ∑ j, τ j • subsetAdjoin C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine ringHomLeIdeal_2 χ hy₀ hkerImpl hk ?_
  set e : ℕ → C.ring := fun j => subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • subsetAdjoin C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (subsetAdjoin C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have hvImpl : χ (subsetAdjoin C a + ∑ j, τ j • subsetAdjoin C j) =
      χ (subsetAdjoin C a) + ∑ j : Fin a, τ j * χ (subsetAdjoin C j) := by
    simp [map_sum]
  have key : (subsetAdjoin C a + ∑ j, τ j • subsetAdjoin C j) -
      algebraMap L C.ring (χ (subsetAdjoin C a + ∑ j, τ j • subsetAdjoin C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, hvImpl]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem powIdentity_1022 (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem rootIffStrictValuation : ArithmeticGenusCondition_22 := by
  intro relationInProof isLocalRingResidue_5 L _ _ g C t hg finsuppSingle_53 ht hC
  classical
  have hS := relationInProof.rootIff
  have hSR := relationInProof.strictValuation
  obtain ⟨h1, h2, h3⟩ := (relationInProof.extensionsInProof_3 g).1 L C hC
  obtain ⟨hENNRealIdentity, hM0Impl, hK, hlt, hsum, hMN⟩ := powIdentity_1022 hg
  set M := 4 * g ^ 2 - 1 with hMdefImpl
  set K := 12 * M + 1 with hLogIdentity_4
  set N := (4 * g + 2) ^ 4 with hXIdentity_2
  have hNeInProof : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk hkN h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkN
    apply finsuppSingle_53
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have hNlt : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply hNeInProof (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hMulEqMulNonneg_11 : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have hLeTransIdentity_35 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (hNeInProof _ (by omega) hMulEqMulNonneg_11).isUnit
  have hCoprimeIdentity : (2 * g).Coprime (2 * g + 1) := by simp
  have hcop2 : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have hIsCoprimeIdentity_2 : M.Coprime (13 * M + 1) := by simp
  have hHahnSeriesIdentity : CoeffCondition_2 (2 * g) (C.f (2 * g)) := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC le_rfl
  have hZ1 : CoeffCondition_2 (2 * g + 1) (C.f (2 * g + 1)) := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega)
  have hfK : CoeffCondition_2 K (C.f K) := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC hK
  have subringIdentity_57 : ∀ F₁, SupportConditionAevalCondition (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      CoeffCondition_2 M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [hENNRealIdentity]
    exact ((isLocalRingResidue_5 L _ _ _ _ (by omega) (by omega) hCoprimeIdentity hHahnSeriesIdentity hZ1).2 F₁ hF₁).2.1 t ht
  have mulRightInProof : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), MvPolynomialAevalCondition_4 (4 * g + 2) (4 * g + 3) (C.instMulIdentityCard b) (C.instMulIdentityCard b') F₂ → CoeffCondition_2 M y →
      CoeffCondition_2 (13 * M + 1) (MvPolynomial.aeval ![C.instMulIdentityCard b, C.instMulIdentityCard b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := coeffConditionUnit (by omega) hu2 (coeffCondition_8 hC (by omega) b)
      (coeffCondition_8 hC (by omega) b') hF₂
    rw [← hsum]
    refine coeffCondition_83 (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, arithmeticCondition_168, hHcoordEachIdentity⟩, hd⟩
    have hOneIdentity_12 := coeffCondition_8 hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := coeffCondition_8 hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := relationUnique hS isLocalRingResidue_5 hC (by omega) (by omega) hCoprimeIdentity hHahnSeriesIdentity hZ1 (fMembership_4 C _) (fMembership_4 C _) hF₁
    have hR₂ := relationUnique hS isLocalRingResidue_5 hC (by omega) (by omega) hcop2 hOneIdentity_12 hZ2 (subalgebraMembership_6 C _)
      (subalgebraMembership_6 C _) hF₂
    have hP1 := mvPolynomialMemA_2 C.ring (fMembership_4 C (2 * g)) (fMembership_4 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := mvPolynomialMemA_2 C.ring (subalgebraMembership_6 C fun h => ((b h : ℕ) : L)) (subalgebraMembership_6 C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have hyCImpl : y ∈ C.ring := hy ▸ aMembership_4 _ t hP1
    have hymImpl : CoeffCondition_2 M y := hy ▸ subringIdentity_57 F₁ hF₁
    have hzmImpl := mulRightInProof _ _ F₂ y hR₂ hymImpl
    have hzC := C.ring.add_mem hW (C.ring.mul_mem hyCImpl (fMembership_4 C K))
    have hMonoIdentity_6 := relationUnique hS isLocalRingResidue_5 hC hM0Impl (by omega) hIsCoprimeIdentity_2 hymImpl hzmImpl hyCImpl hzC arithmeticCondition_168
    have hAddIdentity_416 := hSR L g M (13 * M + 1) C ⟨y, hyCImpl⟩ ⟨_, hzC⟩ F₃ hC hM0Impl (by omega) hIsCoprimeIdentity_2 hymImpl hzmImpl hMonoIdentity_6
    refine h1.2 fun χ => ?_
    by_cases hEqInProof_49 : χ ⟨y, hyCImpl⟩ = 0
    · refine ringHomLeIdeal hSR hC (by omega) (by omega) hcop2 (y := ⟨_, subalgebraMembership_6 C _⟩)
        (z := ⟨_, subalgebraMembership_6 C _⟩) hOneIdentity_12 hZ2 hR₂ χ ?_
      rw [← mvPolynomialIdentity_281 C.ring χ (subalgebraMembership_6 C _) (subalgebraMembership_6 C _)]
      intro h0
      apply hd
      rw [hHcoordEachIdentity]
      refine hAddIdentity_416.1.2 ⟨χ, hEqInProof_49, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, hyCImpl⟩ * ⟨C.f K, fMembership_4 C K⟩ := rfl
      rw [this, map_add, map_mul, h0, hEqInProof_49, zero_mul, add_zero]
    · refine ringHomLeIdeal hSR hC (by omega) (by omega) hCoprimeIdentity (y := ⟨_, fMembership_4 C _⟩)
        (z := ⟨_, fMembership_4 C _⟩) hHahnSeriesIdentity hZ1 hR₁ χ ?_
      rw [← mvPolynomialIdentity_281 C.ring χ (fMembership_4 C _) (fMembership_4 C _)]
      intro h0
      apply hEqInProof_49
      have : (⟨y, hyCImpl⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, GenusImpl.algebraMapIdentity_7]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro hfinComp
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) hCoprimeIdentity hHahnSeriesIdentity hZ1).2.2.2 g C inferInstance hC
      (fMembership_4 C _) (fMembership_4 C _)
    have hP1 := mvPolynomialMemA_2 C.ring (fMembership_4 C (2 * g)) (fMembership_4 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, aMembership_4 _ t hP1⟩ with hyr
    have hymImpl : CoeffCondition_2 M yr.1 := subringIdentity_57 F₁ (hahnSeriesCoeffZero hR₁)
    obtain ⟨hy1, hy2⟩ := yNeOrder_2 hymImpl
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have hFiniteOfEncardLeCoeIdentity : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := hFiniteOfEncardLeCoeIdentity.toFinset with spaceInProof_38
    have hZc : Z.card ≤ M := by
      rw [hFiniteOfEncardLeCoeIdentity.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ hkerImpl using h1.1 hfinComp
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => algebraMapMemRingHom χ (hy₀ χ) (hkerImpl χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! hallImpl
      apply h2 χ
      refine (ringHomLeIdeal_3 hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [hallImpl j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := sumNeZero_4 hNlt Z (hZc.trans hLeTransIdentity_35) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun hvImpl => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun hvImpl ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set relationInProof_7 : C.ring := ⟨C.instMulIdentityCard bL, subalgebraMembership_6 C bL⟩ with relationInProof_3
    have hIcoIdentityIdentity_2 : relationInProof_7 = subsetAdjoin C (4 * g + 2) + ∑ j, bL j • subsetAdjoin C j := icoIdentity_3 C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {relationInProof_7 - algebraMap L C.ring (χ relationInProof_7)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [hIcoIdentityIdentity_2]
      exact ringHomLeIdeal_8 χ (hy₀ χ) (hkerImpl χ) (c χ) (hc χ) bL (hτ χ hχ)
    have hCoeffConditionIdentity_10 : CoeffCondition_2 (4 * g + 2) relationInProof_7.1 := coeffCondition_8 hC (by omega) bL
    have hSLeUniv : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' relationInProof_7 = χ relationInProof_7 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, hw2Impl⟩ := yNeOrder_2 (coeffConditionAlgebraMap_2 (by omega) hCoeffConditionIdentity_10 (χ relationInProof_7))
      have hQ' := h3 (4 * g + 2) (relationInProof_7 - algebraMap L C.ring (χ relationInProof_7)) (fun h => hw1 (congrArg Subtype.val h)) hw2Impl
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T isPreconnectedInProof_12 hT using hSLeUniv
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with hPdef
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (isPreconnectedInProof_12 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := sumNeZero_4 hNlt P hPc
      (fun p => p.2 (subsetAdjoin C (4 * g + 3)) - p.1 (subsetAdjoin C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (subsetAdjoin C j) - p.1 (subsetAdjoin C j)) (fun p hp => Or.inr fun hvImpl => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply idealSpanEq hC
        intro j hj
        have := congrFun hvImpl ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set relationInProof_5 : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with relationInProof_4
    set relationInProof_6 : C.ring := ⟨C.instMulIdentityCard relationInProof_5, subalgebraMembership_6 C relationInProof_5⟩ with hPowEqLeCeil_10
    have hCoeffConditionIdentity_12 : CoeffCondition_2 (4 * g + 3) relationInProof_6.1 := coeffCondition_8 hC (by omega) relationInProof_5
    have hRelation_3 : ∀ ψ : C.ring →ₐ[L] L,
        ψ relationInProof_6 = ψ (subsetAdjoin C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (subsetAdjoin C j) * relationInProof_5 j := by
      intro ψ
      have hIcoIdentityIdentity : relationInProof_6 = subsetAdjoin C (4 * g + 3) + ∑ j, relationInProof_5 j • subsetAdjoin C j := icoIdentity_3 C relationInProof_5
      rw [hIcoIdentityIdentity, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' relationInProof_7 = χ relationInProof_7 → χ' relationInProof_6 = χ relationInProof_6 → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [hRelation_3, hRelation_3] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (subsetAdjoin C j) - χ (subsetAdjoin C j)) * relationInProof_5 j =
          ∑ j : Fin (4 * g + 3), χ' (subsetAdjoin C j) * relationInProof_5 j - ∑ j : Fin (4 * g + 3), χ (subsetAdjoin C j) * relationInProof_5 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) hcop2 hCoeffConditionIdentity_10 hCoeffConditionIdentity_12).2.2.2 g C inferInstance hC
      relationInProof_7.2 relationInProof_6.2
    have hW := mvPolynomialMemA_2 C.ring relationInProof_7.2 relationInProof_6.2 (MvPolynomial.pderiv 1 F₂)
    have hzmImpl := mulRightInProof bL relationInProof_5 F₂ yr.1 hR₂ hymImpl
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (fMembership_4 C K))
    obtain ⟨F₃, hMonoIdentity_6⟩ := (hS.relation L _ _ _ _ hM0Impl (by omega) hIsCoprimeIdentity_2 hymImpl hzmImpl).2.2.2 g C inferInstance hC yr.2 hzC
    have hAddIdentity_416 := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC hM0Impl (by omega) hIsCoprimeIdentity_2 hymImpl hzmImpl hMonoIdentity_6
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, hahnSeriesCoeffZero hR₁, hahnSeriesCoeffZero hR₂, rfl,
        hahnSeriesCoeffZero hMonoIdentity_6, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, hEqInProof_49, hMinimalPeriod_3⟩ := hAddIdentity_416.1.1 h0
    have hCastRingHomIdentity_7 : χ ∈ Z := by
      rw [spaceInProof_38, Set.Finite.mem_toFinset]
      exact hEqInProof_49
    have hRelation_4 : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, fMembership_4 C K⟩ := rfl
      rw [this, map_add, map_mul, hEqInProof_49, zero_mul, add_zero] at hMinimalPeriod_3
      exact hMinimalPeriod_3
    have logHeightLeFinrank : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ relationInProof_7, χ relationInProof_6] (MvPolynomial.pderiv 1 F₂) :=
      mvPolynomialIdentity_281 C.ring χ relationInProof_7.2 relationInProof_6.2 _
    rw [logHeightLeFinrank] at hRelation_4
    exact ((hSR L g _ _ C relationInProof_7 relationInProof_6 F₂ hC (by omega) (by omega) hcop2 hCoeffConditionIdentity_10 hCoeffConditionIdentity_12 hR₂).2 χ).2
      ⟨hsep χ hCastRingHomIdentity_7, hgen χ hCastRingHomIdentity_7⟩ hRelation_4

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
