import P.ArithmeticMiyaokaYau.PlaceIntegrality.DegreeBoundCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SlopeInequality.InterCondition2
import P.CurvesOverFunctionFields.SlopeInequality.HbaseInfinite
import P.CurvesOverFunctionFields.SlopeInequality.DerivationValuationIdentity

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves

namespace SubgroupEquivBoxPminData

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def LeadInlCarrier (V : Submodule k F) (D : EqnLocallyOpensToBaseData k F) : Prop :=
  V ≤ pImpl k D ∧ ∀ P : PlaceImpl k F, ∃ s ∈ V, s ≠ 0 ∧ P.valuationIdentity s + D P = 0

theorem finsuppLeA (A : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [IrreducibleSubmoduleCondition k F]

theorem finsuppEqSub (A : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) : EqnLocallyOpensToBaseData.asIdealEqP (A - Finsupp.single P 1) = A.asIdealEqP - 1 := by
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem supportIdentitySumLeSumLe {A B : EqnLocallyOpensToBaseData k F} (h : A ≤ B) : A.asIdealEqP ≤ B.asIdealEqP := by
  have : 0 ≤ EqnLocallyOpensToBaseData.asIdealEqP (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree] at this
  omega

variable (cl : CardInjectiveSupportMonomialPrimes)
include cl

theorem degreeNonneg {A : EqnLocallyOpensToBaseData k F} (h : pImpl k A ≠ ⊥) : 0 ≤ A.asIdealEqP :=
  not_lt.mp fun h' => h (cl.arithmeticCondition_5 k F A h')

theorem finsuppIffValuationIdentity {A : EqnLocallyOpensToBaseData k F} {P : PlaceImpl k F} {s : F} (h : s ∈ pImpl k A) :
    s ∉ pImpl k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.valuationIdentity s + A P = 0 := by
  classical
  rw [cl.placeCondition] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.valuationIdentityIff s0).mp (h Q)
    rw [Q.valuationIdentityIff s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.valuationIdentityIff s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem existsToNatAbsurd {V : Submodule k F} (hV : V ≠ ⊥) {A : EqnLocallyOpensToBaseData k F} (h : V ≤ pImpl k A) : ∃ D ≤ A, LeadInlCarrier V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.asIdealEqP < n := ⟨A.asIdealEqP.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (degreeNonneg cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ pImpl k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [finsuppEqSub]; omega)
      exact ⟨D, h1.trans (finsuppLeA A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (finsuppIffValuationIdentity cl (h s1)).mp s2⟩

theorem finrankBound_87 {A B : EqnLocallyOpensToBaseData k F} (h : A ≤ B) : finrank k (pImpl k A) ≤ finrank k (pImpl k B) :=
  have := cl.ratFunc_5 k F B
  Submodule.finrank_mono (withZeroExpLeExpLe cl.placeCondition h)

theorem botIffFinrank {A : EqnLocallyOpensToBaseData k F} : pImpl k A ≠ ⊥ ↔ 0 < finrank k (pImpl k A) := by
  have := cl.ratFunc_5 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem finrankIffValuationIdentity {A : EqnLocallyOpensToBaseData k F} {P : PlaceImpl k F} : finrank k (pImpl k (A - Finsupp.single P 1)) < finrank k (pImpl k A) ↔
    ∃ s ∈ pImpl k A, s ≠ 0 ∧ P.valuationIdentity s + A P = 0 := by
  have := cl.ratFunc_5 k F A
  have := cl.ratFunc_5 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (finsuppIffValuationIdentity cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (withZeroExpLeExpLe cl.placeCondition (finsuppLeA A P)) fun e => (finsuppIffValuationIdentity cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem mulMemIteratedPreimage {A B : EqnLocallyOpensToBaseData k F} {s t : F} (hs : s ∈ pImpl k A) (ht : t ∈ pImpl k B) : s * t ∈ pImpl k (A + B) :=
  ((SlopeInequality.interCondition cl k F X).2 A).2.1 B s hs t ht

theorem finrankBound_138 (A : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) :
    finrank k (pImpl k A) ≤ finrank k (pImpl k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.saturationInProof k F X A
  have h2 := cl.saturationInProof k F X (A - Finsupp.single P 1)
  have h3 := finrankBound_87 cl (sub_le_sub_left (finsuppLeA A P) X.K)
  rw [finsuppEqSub] at h2
  omega

theorem rankIdentity_7 {A B : EqnLocallyOpensToBaseData k F} (hA : 0 < finrank k (pImpl k A)) (hB : 0 < finrank k (pImpl k B)) :
    finrank k (pImpl k A) + finrank k (pImpl k B) ≤ finrank k (pImpl k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.asIdealEqP + B.asIdealEqP < n := ⟨(A.asIdealEqP + B.asIdealEqP).toNat + 1, by omega⟩
  have := cl.ratFunc_8 k F
  obtain ⟨P⟩ : Nonempty (PlaceImpl k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := degreeNonneg cl ((botIffFinrank cl).mpr hA)
    have := degreeNonneg cl ((botIffFinrank cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [finsuppEqSub]; omega)
    have b1Impl := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [finsuppEqSub]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at b1Impl
    have a2 := finrankBound_138 cl X A P
    have b2Impl := finrankBound_138 cl X B P
    have c1 := finrankBound_87 cl (finsuppLeA (A + B) P)
    by_cases a3 : finrank k (pImpl k (A - Finsupp.single P 1)) < finrank k (pImpl k A)
    · by_cases b3Impl : finrank k (pImpl k (B - Finsupp.single P 1)) < finrank k (pImpl k B)
      · obtain ⟨s, s1, s2, s3Impl⟩ := (finrankIffValuationIdentity cl).mp a3
        obtain ⟨t, t1, t2, t3Impl⟩ := (finrankIffValuationIdentity cl).mp b3Impl
        have c2 := (finrankIffValuationIdentity cl (A := A + B) (P := P)).mpr ⟨s * t, mulMemIteratedPreimage cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.unfoldVAdd k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem pullMembership {A : EqnLocallyOpensToBaseData k F} (h : 0 ≤ A) : 0 < finrank k (pImpl k A) :=
  (botIffFinrank cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, withZeroExpLeExpLe cl.placeCondition h (algebraMapMembership_4 cl.placeCondition cl.ratFunc 1), by simp⟩)

theorem finrankEqGenus_7 : finrank k (pImpl k X.K) = genusImpl k F := by
  have h1 := cl.saturationInProof k F X X.K
  have h2 := cl.finrankCondition k F 0 le_rfl
  have h3 := pullMembership cl (A := (0 : EqnLocallyOpensToBaseData k F)) le_rfl
  have h4 := cl.ratFunc_7 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem finrankBound_55 {V : Submodule k F} (hV : V ≠ ⊥) {D : EqnLocallyOpensToBaseData k F} (h : V ≤ pImpl k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.asIdealEqP := by
  have := cl.ratFunc_5 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := rankIdentity_7 cl X ((botIffFinrank cl).mp (ne_bot_of_le_ne_bot hV h)) (pullMembership cl (sub_nonneg.mpr hD))
  have h2 := cl.saturationInProof k F X D
  rw [add_sub_cancel, finrankEqGenus_7 cl X] at h1
  omega

theorem LeadInlCarrier.mul {V : Submodule k F} {D B : EqnLocallyOpensToBaseData k F} (h : LeadInlCarrier V D)
    (hB : 2 * (genusImpl k F : ℤ) - 2 < B.asIdealEqP - D.asIdealEqP) : V * pImpl k B = pImpl k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => mulMemIteratedPreimage cl X (h.1 hs) ht)
    (SlopeInequality.hbaseInfinite cl (SlopeInequality.interCondition cl) k F X D B V h.1 h.2 (by rwa [EqnLocallyOpensToBaseData.aevalLeTotalDegree]))

theorem pderivDivisibilityMembership {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.placeCondition] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.ratFunc_3 k F P
  obtain ⟨z0, z1Impl⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.oneLeFinrank (-((7 : ℤ) • X.K + 0) P) c → P.oneLeFinrank 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.leTransInProof ?_ (P.algebraMapInProof_3 cl.unfoldVAdd hc (.inr le_rfl))
    rw [P.orderIdentity_3 cl.unfoldVAdd (inv_ne_zero z0), P.orderIdentity cl.unfoldVAdd z0]
    simp [z1Impl]
  have d : ∀ c : F, P.oneLeFinrank 0 c → P.oneLeFinrank 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((SlopeInequality.derivationValuationIdentity cl k F X P z hz).2 c hc).1 1
  have w := P.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop (P.algebraMapInProof_3 cl.unfoldVAdd (r a (h P)) (d _ (r a' (h' P))))
    (P.algebraMapInProof_3 cl.unfoldVAdd (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.algebraMapInProof_3 cl.unfoldVAdd w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.orderIdentity_3 cl.unfoldVAdd z0] at w'
  refine P.leTransInProof ?_ w'
  simp [z1Impl]

theorem spanEqAdd (hg : 2 ≤ genusImpl k F) :
    LeadInlCarrier (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact pderivDivisibilityMembership cl X h h'
  have hPrimrecGtZip : EqnLocallyOpensToBaseData.asIdealEqP ((7 : ℤ) • X.K + 0) = 7 * (2 * genusImpl k F - 2) := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.ratFunc_7]
  obtain ⟨a, h, a0, a1⟩ := ((SlopeInequality.interCondition cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', b0Impl, b1Impl⟩ := ((SlopeInequality.interCondition cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [finsuppEqSub]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at b1Impl
  obtain ⟨z0, z1Impl⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P (z := a' / a)
    (by rw [P.valuationIdentityIdentity_2 cl.unfoldVAdd b0Impl a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', withZeroExpLeExpLe cl.placeCondition (finsuppLeA _ P) h', rfl⟩, ?_⟩
  rw [e, cl.unfoldVAdd k F P _ _ (pow_ne_zero 2 a0) z0, P.orderIdentity_3 cl.unfoldVAdd a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end SubgroupEquivBoxPminData

theorem addZeroUnfold (cl : CardInjectiveSupportMonomialPrimes) : FrameGenusCondition := by
  intro k K _ _ _ _ X hg
  have h := (SubgroupEquivBoxPminData.spanEqAdd cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.ratFunc_7 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (pImpl k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end Arithmetic.Parshin.SlopeInequality
