import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.AddIdentityDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

theorem finCasesHsmul (P : (Fin 3 → ℚ) → Prop) (haddImpl : ∀ p q, P p → P q → P (p + q))
    (hsmulImpl : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact haddImpl _ _ (haddImpl _ _ (hsmulImpl _ _ h0) (hsmulImpl _ _ h1)) (hsmulImpl _ _ h2)

theorem colIdentityEqZero_2 (p : Fin 3 → ℚ) : colIdentity p 0 = 0 := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityEqZero_3 (p : Fin 3 → ℚ) : colIdentity 0 p = 0 := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_12 : colIdentity ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_6 : (1 / 2 : ℚ) • colIdentity ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_8 : (-1 : ℚ) • colIdentity ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_7 : (-1 / 2 : ℚ) • colIdentity ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem finCasesInProof_7 (P : (Fin 3 → ℚ) → Prop) (haddImpl : ∀ p q, P p → P q → P (p + q))
    (hsmulImpl : ∀ (t : ℚ) p, P p → P (t • p)) (hbrImpl : ∀ r p, P p → P (colIdentity r p)) (p : Fin 3 → ℚ)
    (hp : P p) (hNeInProof : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hNeInProof; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hsmulImpl _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • colIdentity ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [colIdentity, h1, h2]
        rw [← e]; exact hsmulImpl _ _ (hbrImpl _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • colIdentity ![1, 0, 0] (colIdentity ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [colIdentity]; field_simp
      rw [← e]; exact hsmulImpl _ _ (hbrImpl _ _ (hbrImpl _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← colIdentityIdentity_7]; exact hsmulImpl _ _ (hbrImpl _ _ he0)
  have he2Impl : P ![0, 0, 1] := by
    rw [← colIdentityIdentity_8]; exact hsmulImpl _ _ (hbrImpl _ _ he1)
  exact finCasesHsmul P haddImpl hsmulImpl he0 he1 he2Impl

theorem submoduleExistsMemNeZeroOfNeBot_2 : SubmoduleColIdentityCondition_2 := by
  intro J hJImpl hNeInProof
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  rw [eq_top_iff]
  intro q _
  exact finCasesInProof_7 (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) hJImpl p hp hp0 q

end MatrixGroupsMaxSynthPendingDepthTheory

theorem hb2InProof : SubmoduleColIdentityCondition_2 := MatrixGroupsMaxSynthPendingDepthTheory.submoduleExistsMemNeZeroOfNeBot_2

end JInvariantUnlikelyIntersections.I

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

theorem mvPolynomialLtTotalDegree_2 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem qEqMvPolynomial {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem ideal_zero {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction hdegImpl : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra hNeInProof
      exact hNeInProof (ih _ (hdegImpl ▸ mvPolynomialLtTotalDegree_2 b Q hNeInProof) _ rfl (hd Q hQ b))
    have e := qEqMvPolynomial Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem hsurjHsmul_3 (h3bImpl : MvPolynomialColIdentityCondition) : IndepConditionMvPolynomialCondition := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, haddImpl, hsmulImpl, hHsmul⟩ := h3bImpl n X.α0 X.S0
  have matrixMembership_3 : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨hOneIdentity_16, hValueNeZero_17, hSubtype, hSubtype_2⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have hHb2_3 : hOneIdentity_16 a = 0 := hSubtype
    have hHb2_2 : hOneIdentity_16 b ≠ 0 := hSubtype_2
    refine finCasesInProof_7 (fun q => ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (hOneIdentity_16 b)
      ⟨hOneIdentity_16, hValueNeZero_17, hHb2_3, rfl⟩ hHb2_2
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨finiteIndexInProof, hAevalIffEval, ha', hb'⟩
      exact ⟨ξ + finiteIndexInProof, haddImpl _ hξ _ hAevalIffEval, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, hsmulImpl t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, polynomialCondition_13⟩ := hsurj b.1 b.2 r
      have hHb2 : η b = r := polynomialCondition_13
      refine ⟨colIdentity_4 η ξ, hHsmul _ hη _ hξ, ?_, ?_⟩
      · simp only [colIdentity_4, ha, colIdentityEqZero_2]
      · simp only [colIdentity_4, hb, hHb2]
  have withBotRecBotCoe : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A haAImpl ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have hMem_21 : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ b = colIdentity r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, polynomialCondition_13, algebraMapInProof_165⟩ := ih b hMem_21 r
        obtain ⟨ζ, hζ, hQQ, hValueNeZero_28⟩ := matrixMembership_3 a b (Ne.symm hba) s
        refine ⟨colIdentity_4 η ζ, hHsmul _ hη _ hζ, by simp only [colIdentity_4, polynomialCondition_13, hValueNeZero_28], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [colIdentity_4, hQQ, colIdentityEqZero_2]
        · simp only [colIdentity_4, algebraMapInProof_165 x hx, colIdentityEqZero_3]
      refine finCasesHsmul (fun q => ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨finiteIndexInProof, hAevalIffEval, hIfPosIdentity, hb2'⟩
        exact ⟨ξ + finiteIndexInProof, haddImpl _ hξ _ hAevalIffEval, by simp [hb1, hIfPosIdentity],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, hsmulImpl t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans colIdentityIdentity_12, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, hsmulImpl _ _ hξ, by rw [Pi.smul_apply, hb1, colIdentityIdentity_6],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, hsmulImpl _ _ hξ, by rw [Pi.smul_apply, hb1, colIdentityIdentity_8],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have hderImpl : ∀ b : X.S0, ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, aevalEqPolynomial ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := withBotRecBotCoe (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [aevalEqPolynomial, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [mvPolynomialInProof_282]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [mvPolynomialInProof_282]
  have hd : ∀ Q ∈ mvPolynomialInProof_205 X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ mvPolynomialInProof_205 X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := hderImpl b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ mvPolynomialInProof_205 X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact ideal_zero _ hd hc Q hQ

theorem hsurjHsmul_4 (h3bImpl : MvPolynomialColIdentityCondition) : IndepConditionMvPolynomialCondition_2 := by
  intro n X hsurj i hi k hk _ hkerImpl
  classical
  obtain ⟨_, haddImpl, hsmulImpl, hHsmul⟩ := h3bImpl n X.α0 X.S0
  have hsub : ∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ∀ finiteIndexInProof ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ - finiteIndexInProof ∈ mvPolynomialInProof_305 X.α0 X.S0 := by
    intro ξ hξ finiteIndexInProof hAevalIffEval
    have := haddImpl ξ hξ _ (hsmulImpl (-1) finiteIndexInProof hAevalIffEval)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := hkerImpl _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (haddImpl _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (hsmulImpl t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have hSurjectiveEqBy_4 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, hPowEqDivPow⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, hPowEqDivPow]⟩
  have hInjectiveEqLinearMap : Function.Injective L := LinearMap.injective_iff_surjective.mpr hSurjectiveEqBy_4
  have hbij : Function.Bijective L := ⟨hInjectiveEqLinearMap, hSurjectiveEqBy_4⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hHsmul _ (hFg p) _ (hFg r))
    simp only [colIdentity_4, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end MatrixGroupsMaxSynthPendingDepthTheory

theorem hsurjHsmul_2 : IndepConditionMvPolynomialCondition := MatrixGroupsMaxSynthPendingDepthTheory.hsurjHsmul_3 addIdentityDerivation

theorem hsurjHsmul : IndepConditionMvPolynomialCondition_2 := MatrixGroupsMaxSynthPendingDepthTheory.hsurjHsmul_4 addIdentityDerivation

end JInvariantUnlikelyIntersections.I
