import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Std
import P.EllipticTranscendence.DifferentialElimination.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.CoeffXMulAdjoin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem finCasesHsmul (P : (Fin 3 → C) → Prop) (haddImpl : ∀ p q, P p → P q → P (p + q))
    (hsmulImpl : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact haddImpl _ _ (haddImpl _ _ (hsmulImpl _ _ h0) (hsmulImpl _ _ h1)) (hsmulImpl _ _ h2)

theorem colIdentityEqZero_2 (p : Fin 3 → C) : colIdentity p 0 = 0 := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityEqZero_3 (p : Fin 3 → C) : colIdentity 0 p = 0 := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_9 : colIdentity (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_10 : (1 / 2 : C) • colIdentity (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_8 : (-1 : C) • colIdentity (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_7 : (-1 / 2 : C) • colIdentity (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem finCasesInProof_7 (P : (Fin 3 → C) → Prop) (haddImpl : ∀ p q, P p → P q → P (p + q))
    (hsmulImpl : ∀ (t : C) p, P p → P (t • p)) (hbrImpl : ∀ r p, P p → P (colIdentity r p)) (p : Fin 3 → C)
    (hp : P p) (hNeInProof : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hNeInProof; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hsmulImpl _ _ hp
      · have e : ((p 1)⁻¹ : C) • colIdentity ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [colIdentity, h1, h2]
        rw [← e]; exact hsmulImpl _ _ (hbrImpl _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • colIdentity ![1, 0, 0] (colIdentity ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [colIdentity] <;> field_simp
      rw [← e]; exact hsmulImpl _ _ (hbrImpl _ _ (hbrImpl _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← colIdentityIdentity_7]; exact hsmulImpl _ _ (hbrImpl _ _ he0)
  have he2Impl : P ![0, 0, 1] := by
    rw [← colIdentityIdentity_8]; exact hsmulImpl _ _ (hbrImpl _ _ he1)
  exact finCasesHsmul P haddImpl hsmulImpl he0 he1 he2Impl

variable {ι : Type}

theorem colIdentityIdentity_41 (h : Submodule C (ι → Fin 3 → C)) (hbrImpl : ∀ u ∈ h, ∀ v ∈ h, colIdentity_4 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (hkerImpl : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := hkerImpl _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have hSurjectiveEqBy_4 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, hNIdentity_2⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, hNIdentity_2]⟩
  have hInjectiveEqLinearMap : Function.Injective L := LinearMap.injective_iff_surjective.mpr hSurjectiveEqBy_4
  have hbij : Function.Bijective L := ⟨hInjectiveEqLinearMap, hSurjectiveEqBy_4⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hbrImpl _ (hFg p) _ (hFg q))
    simp only [colIdentity_4, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem hEqTop [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (hbrImpl : ∀ u ∈ h, ∀ v ∈ h, colIdentity_4 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have matrixMembership_3 : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, hAlgebraicIndepOn_4, hAlgebraicIndepOn_5⟩ := hN a b hab
    refine finCasesInProof_7 (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, hAlgebraicIndepOn_4, rfl⟩ hAlgebraicIndepOn_5
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨colIdentity_4 w u, hbrImpl _ hw _ hu, ?_, ?_⟩
      · simp only [colIdentity_4, ha, colIdentityEqZero_2]
      · simp only [colIdentity_4, hb, hwb]
  have withBotRecBotCoe : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A haAImpl ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have hMem_21 : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = colIdentity r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, hwA⟩ := ih b hMem_21 r
        obtain ⟨z, hz, hza, hzb⟩ := matrixMembership_3 a b (Ne.symm hba) q
        refine ⟨colIdentity_4 w z, hbrImpl _ hw _ hz, by simp only [colIdentity_4, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [colIdentity_4, hza, colIdentityEqZero_2]
        · simp only [colIdentity_4, hwA x hx, colIdentityEqZero_3]
      refine finCasesHsmul (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', hIfPosIdentity, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, hIfPosIdentity],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans colIdentityIdentity_9, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, colIdentityIdentity_10],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, colIdentityIdentity_8],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := withBotRecBotCoe (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end SubsetSdiffUnionPairEqSingletonTheory

theorem hsurjPushNeg : UnlikelyIntersections.S.CharZeroSubmoduleCondition := by
  intro C _ _ ι _ h hbrImpl hNeInProof hsurj
  classical
  by_contra hcon
  apply hNeInProof
  refine SubsetSdiffUnionPairEqSingletonTheory.hEqTop h hbrImpl hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, SubsetSdiffUnionPairEqSingletonTheory.colIdentityIdentity_41 h hbrImpl hsurj i k hno⟩

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem supIdentityEqAlgebraMap (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    supIdentity C K ι u i j = algebraMap C K (u i j) := rfl

theorem algebraicIndepOn_2 (h3f : CharZeroDerivationCondition_23) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def matrixInProof_36 (h3f : CharZeroDerivationCondition_23) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := stdInProof_3 t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [stdInProof_3] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [stdInProof_3, algebraicIndepOn_2 h3f] using e

theorem matrixIdentity_1035 (h3f : CharZeroDerivationCondition_23) (t l s r : ι → K) (δ : Derivation C K K) :
    matrixInProof_36 h3f t l s r δ = stdInProof_3 t l s r δ := rfl

theorem submoduleEqLinearMap_3 (h3f : CharZeroDerivationCondition_23) (t l s r : ι → K) :
    submoduleInProof_358 C t l s r = LinearMap.range (matrixInProof_36 (C := C) h3f t l s r) := by
  unfold submoduleInProof_358
  rw [show Set.range (stdInProof_3 (C := C) t l s r) = Set.range (matrixInProof_36 (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem submoduleIffDerivation (h3f : CharZeroDerivationCondition_23) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ submoduleInProof_358 C t l s r ↔ ∃ δ : Derivation C K K, stdInProof_3 t l s r δ = v := by
  rw [submoduleEqLinearMap_3 h3f]; rfl

theorem colIdentityEqAlgebraMap (u v : Fin 3 → C) :
    colIdentity (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (colIdentity u v j) := by
  funext j; fin_cases j <;> simp [colIdentity, map_ofNat]

theorem submoduleEqTop_33 [Fintype ι] : Submodule.span K (Set.range (supIdentity C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • supIdentity C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [supIdentityEqAlgebraMap, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem stdEqZero (h3a : CharZeroDerivationCondition_18) {t l s r : ι → K} {DsImpl : Set (Derivation C K K)}
    (hs : Std C K ι t l s r DsImpl) (D : Derivation C K K) (hD : D ∈ DsImpl) :
    stdInProof_3 t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, e3Impl⟩ := hs.aevalNeEval D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.valueNeZero_33 i) e1 e2 e3Impl

end Omega

end SubsetSdiffUnionPairEqSingletonTheory

open SubsetSdiffUnionPairEqSingletonTheory in
theorem matrixHsurj (algebraicIndepOn_3 : CharZeroIntermediateFieldCondition_32) (h3a : CharZeroDerivationCondition_18) (h3f : CharZeroDerivationCondition_23) : CharZeroIsAlgClosedCondition_84 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs hr hU
  obtain ⟨hfin, hle⟩ := algebraicIndepOn_3 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := matrixInProof_36 (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← submoduleEqLinearMap_3 h3f]; exact hU
  have hkerImpl : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := stdEqZero h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hkerImpl (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open SubsetSdiffUnionPairEqSingletonTheory in
theorem eqTopIffSubmodule (lamInProof_86 : CharZeroIsAlgClosedCondition_84) : CharZeroIsAlgClosedCondition_93 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs hr htop
  apply lamInProof_86 C K ι t l s r DsImpl hs hr
  rw [eq_top_iff, ← submoduleEqTop_33 (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ submoduleInProof_34 C t l s r := by rw [htop]; trivial
  exact this

open SubsetSdiffUnionPairEqSingletonTheory in
theorem huSupIdentity (h3bImpl : CharZeroDerivationCondition_17) (h3f : CharZeroDerivationCondition_23) : CharZeroIsAlgClosedCondition_89 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs u hu v hvImpl
  have hu' : supIdentity C K ι u ∈ submoduleInProof_358 C t l s r := hu
  have hv' : supIdentity C K ι v ∈ submoduleInProof_358 C t l s r := hvImpl
  rw [submoduleIffDerivation h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', hLe_2⟩ := hv'
  show supIdentity C K ι (colIdentity_4 u v) ∈ submoduleInProof_358 C t l s r
  rw [submoduleIffDerivation h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := h3bImpl C K (t i) (l i) (s i) (r i) δ δ' (hs.valueNeZero_33 i) (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun hLe_2 i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (colIdentity (u i) (v i) j)
  rw [e, e1, e2, colIdentityEqAlgebraMap]
  funext j
  simp

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def natDegreeBound (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem submoduleMembership_144 (h3a : CharZeroDerivationCondition_18) (h3bImpl : CharZeroDerivationCondition_17) (h3f : CharZeroDerivationCondition_23) {t l s r : ι → K}
    {DsImpl : Set (Derivation C K K)} (hs : Std C K ι t l s r DsImpl) (D : Derivation C K K) (hD : D ∈ DsImpl)
    (v : ι → Fin 3 → K) (hvImpl : v ∈ submoduleInProof_358 C t l s r) : natDegreeBound D v ∈ submoduleInProof_358 C t l s r := by
  rw [submoduleIffDerivation h3f] at hvImpl ⊢
  obtain ⟨δ', rfl⟩ := hvImpl
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := stdEqZero h3a hs D hD
  funext i
  have e := h3bImpl C K (t i) (l i) (s i) (r i) D δ' (hs.valueNeZero_33 i) (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, colIdentityEqZero_3]
  funext j
  simp

theorem submoduleSubmodule_18 (h3a : CharZeroDerivationCondition_18) (h3bImpl : CharZeroDerivationCondition_17) (h3f : CharZeroDerivationCondition_23) [Fintype ι] {t l s r : ι → K}
    {DsImpl : Set (Derivation C K K)} (hs : Std C K ι t l s r DsImpl) :
    submoduleInProof_358 C t l s r ≤ Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := submoduleInProof_358 C t l s r
  set W := Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have hSuppIff : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have hSuppEqBy : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v hv0Impl
    by_contra hno
    push_neg at hno
    apply hv0Impl
    funext i j
    by_contra hNeInProof
    exact hno (i, j) ((hSuppIff v (i, j)).mpr hNeInProof)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v hvImpl => H _ v hvImpl le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra hv0Impl
      obtain ⟨p, hp⟩ := hSuppEqBy v hv0Impl
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v hvImpl hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have hWBound : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := hSuppEqBy w hw0
      have hwp : w p.1 p.2 ≠ 0 := (hSuppIff w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with submoduleInProof_696
      have hv' : v - c • w ∈ V := V.sub_mem hvImpl (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [hSuppIff] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, submoduleInProof_696, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [hSuppIff]
          intro polynomialAeval_26
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra hNeInProof
            exact (hSuppIff v q).mp (hws ((hSuppIff w q).mpr hNeInProof)) polynomialAeval_26
          simp [polynomialAeval_26, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c hWBound)
      simpa using this
    · by_cases hv0Impl : v = 0
      · rw [hv0Impl]; exact W.zero_mem
      obtain ⟨p, hp⟩ := hSuppEqBy v hv0Impl
      have hvp : v p.1 p.2 ≠ 0 := (hSuppIff v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with starProjectionInProof
      have huV : u ∈ V := V.smul_mem _ hvImpl
      have hupImpl : u p.1 p.2 = 1 := by simp [starProjectionInProof, hvp]
      have hconst : ∀ D ∈ DsImpl, natDegreeBound D u = 0 := by
        intro D hD
        by_contra hNeInProof
        have hsubD : supp (natDegreeBound D u) ⊆ supp v := by
          intro q hq
          rw [hSuppIff] at hq
          rw [hSuppIff]
          intro polynomialAeval_26
          apply hq
          simp [natDegreeBound, starProjectionInProof, polynomialAeval_26]
        apply hA
        refine ⟨natDegreeBound D u, submoduleMembership_144 h3a h3bImpl h3f hs D hD u huV, hNeInProof, hsubD, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hsubD]
        refine ⟨p, hp, ?_⟩
        rw [hSuppIff]
        simp [natDegreeBound, hupImpl]
      have hkerImpl : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [natDegreeBound] using this
      choose c hc using hkerImpl
      have hcu : supIdentity C K ι c = u := by funext i j; exact hc i j
      have hCLeH : c ∈ submoduleInProof_34 C t l s r := by
        show supIdentity C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • supIdentity C K ι c := by
        rw [hcu, starProjectionInProof, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, hCLeH, rfl⟩)

end Stable

end SubsetSdiffUnionPairEqSingletonTheory

open SubsetSdiffUnionPairEqSingletonTheory in
theorem leAntisymmSubmoduleSubmodule (h3a : CharZeroDerivationCondition_18) (h3bImpl : CharZeroDerivationCondition_17) (h3f : CharZeroDerivationCondition_23) : CharZeroIsAlgClosedCondition_81 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs
  apply le_antisymm
  · exact submoduleSubmodule_18 h3a h3bImpl h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section algebraicIndepOn_6

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem colIdentityIdentity_42 (p p' q : Fin 3 → K) : colIdentity (p + p') q = colIdentity p q + colIdentity p' q := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_23 (c : K) (p q : Fin 3 → K) : colIdentity (c • p) q = c • colIdentity p q := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_38 (p q q' : Fin 3 → K) : colIdentity p (q + q') = colIdentity p q + colIdentity p q' := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_40 (c : K) (p q : Fin 3 → K) : colIdentity p (c • q) = c • colIdentity p q := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

def linearMapColIdentity : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K colIdentity colIdentityIdentity_42 colIdentityIdentity_23 colIdentityIdentity_38 colIdentityIdentity_40

theorem colIdentityIdentity_26 (p q : Fin 3 → K) : linearMapColIdentity p q = colIdentity p q := rfl

noncomputable def matrixInProof_705 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem matrixInProof_813 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    matrixInProof_705 (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem singleAlgebraMap (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem colIdentityEqMatrix_3 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q))
    (p q : Fin 3 → K) : colIdentity (matrixInProof_705 θ *ᵥ p) (matrixInProof_705 θ *ᵥ q) = matrixInProof_705 θ *ᵥ colIdentity p q := by
  have key : (linearMapColIdentity (K := K)).compl₁₂ (matrixInProof_705 (K := K) θ).mulVecLin (matrixInProof_705 (K := K) θ).mulVecLin =
      (linearMapColIdentity (K := K)).compr₂ (matrixInProof_705 (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, colIdentityIdentity_26]
    rw [singleAlgebraMap (C := C) a, singleAlgebraMap (C := C) b, matrixInProof_813, matrixInProof_813, colIdentityEqAlgebraMap,
      colIdentityEqAlgebraMap, matrixInProof_813, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    colIdentityIdentity_26] using this

theorem matrixEqColIdentity (p x : Fin 3 → K) : matrixInProof_491 p *ᵥ x = colIdentity p x := by
  funext j
  fin_cases j <;> simp [matrixInProof_491, colIdentity, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixIdentity_316 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q))
    (q : Fin 3 → K) : matrixInProof_491 (matrixInProof_705 θ *ᵥ q) * matrixInProof_705 θ = matrixInProof_705 θ * matrixInProof_491 q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrixEqColIdentity, matrixEqColIdentity, colIdentityEqMatrix_3 θ hθ]

theorem mulEqAdd_50 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem matrixInProof_942 (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (matrixInProof_705 (K := K) θ).map δ = 0 := by
  ext a b
  simp [matrixInProof_705]

theorem matrixEqZero_179 (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def matrixInProof_829 {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  matrixInProof_454 (t k) (s k) (r k) * matrixInProof_705 θ * (matrixInProof_454 (t i) (s i) (r i))⁻¹

theorem matrixIdentity_1181 (lamInProof_81 : CharZeroMatrixCondition_6) (proofInProof : CharZeroDerivationCondition_21) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {DsImpl : Set (Derivation C K K)} (hs : Std C K ι t l s r DsImpl)
    (hU : submoduleInProof_358 C t l s r = Submodule.span K (supIdentity C K ι '' (submoduleInProof_34 C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (colIdentity p q) = colIdentity (θ p) (θ q))
    (submoduleInProof_683 : ∀ u ∈ submoduleInProof_34 C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (matrixInProof_829 θ t s r i k).map δ =
      δ (l k) • (IsogenyEstimates.M.matrixInProof_135 (l k) * matrixInProof_829 θ t s r i k) - δ (l i) • (matrixInProof_829 θ t s r i k * IsogenyEstimates.M.matrixInProof_135 (l i)) := by
  have hL1Impl : ∀ v ∈ submoduleInProof_358 C t l s r, v k = matrixInProof_705 θ *ᵥ v i := by
    intro v hvImpl
    rw [hU] at hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = matrixInProof_705 θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [submoduleInProof_683 u hu, matrixInProof_813]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have hMatrixIdentity_108 : omega (t k) (l k) (s k) (r k) δ = matrixInProof_705 θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    hL1Impl _ (Submodule.subset_span ⟨δ, rfl⟩)
  have hdetImpl : IsUnit (matrixInProof_454 (t i) (s i) (r i)).det := by
    rw [lamInProof_81 K (t i) (s i) (r i) (hs.valueNeZero_33 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ hdetImpl
  have hNM := Matrix.nonsing_inv_mul _ hdetImpl
  set Mi := matrixInProof_454 (t i) (s i) (r i) with hLe_76
  set intermediateFieldMatrix := matrixInProof_454 (t k) (s k) (r k) with hMk
  set Ni := Mi⁻¹ with hNi
  set intermediateFieldInProof := matrixInProof_705 (K := K) θ with intermediateFieldInProof_131
  have hNdImpl : Ni.map δ = -(Ni * (Mi.map δ * Ni)) := by
    have e := mulEqAdd_50 δ Mi Ni
    rw [hMN, matrixEqZero_179] at e
    have e2 : Ni * (Mi.map δ * Ni + Mi * Ni.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc Ni Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := proofInProof C K (t i) (l i) (s i) (r i) δ (hs.valueNeZero_33 i) (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
  have hk := proofInProof C K (t k) (l k) (s k) (r k) δ (hs.valueNeZero_33 k) (hs.hValueNeZero_13 k) (hs.hOneDistinct k)
  rw [hMatrixIdentity_108] at hk
  rw [← hLe_76] at hi
  rw [← hMk] at hk
  have hcomm := matrixIdentity_316 θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      matrixInProof_491 (intermediateFieldInProof *ᵥ omega (t i) (l i) (s i) (r i) δ) * (intermediateFieldInProof * X) =
        intermediateFieldInProof * (matrixInProof_491 (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have cardInProof_143 : ∀ X : Matrix (Fin 3) (Fin 3) K, Ni * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (intermediateFieldMatrix * intermediateFieldInProof * Ni).map δ = δ (l k) • (IsogenyEstimates.M.matrixInProof_135 (l k) * (intermediateFieldMatrix * intermediateFieldInProof * Ni)) -
    δ (l i) • (intermediateFieldMatrix * intermediateFieldInProof * Ni * IsogenyEstimates.M.matrixInProof_135 (l i))
  rw [mulEqAdd_50, mulEqAdd_50, matrixInProof_942, hNdImpl, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', cardInProof_143, hMN, Matrix.mul_one]
  abel

end algebraicIndepOn_6

end SubsetSdiffUnionPairEqSingletonTheory

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section algebraicIndepOn_7

open Matrix

theorem intermediateFieldInProof_116 {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem haveIFiniteDimensional_5 {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem isAlgebraicInProof_138 {C K : Type} [Field C] [Field K] [Algebra C K] {zilberPinkHeightsIdentity : IntermediateField C K}
    (E1Impl : IntermediateField C K) (L' : IntermediateField zilberPinkHeightsIdentity K) (hle : ∀ y ∈ E1Impl, y ∈ L')
    [Algebra.IsAlgebraic E1Impl K] : Algebra.IsAlgebraic L' K := by
  let f : E1Impl →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra E1Impl L' := f.toAlgebra
  haveI : IsScalarTower E1Impl L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := E1Impl)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem transcendentalInclusion {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ zilberPinkHeightsIdentity : IntermediateField C K, A \ {x} ⊆ zilberPinkHeightsIdentity ∧ Transcendental zilberPinkHeightsIdentity x ∧
      Module.Finite (IntermediateField.adjoin zilberPinkHeightsIdentity {x}) K ∧ (⊤ : IntermediateField zilberPinkHeightsIdentity K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, intermediateFieldInProof_116 hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have hsetImpl : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨hyBImpl, hyx⟩; exact ⟨⟨y, hyBImpl⟩, hyx, rfl⟩
    rw [hsetImpl] at h1
    exact h1
  · set zilberPinkHeightsIdentity := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin zilberPinkHeightsIdentity ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := isAlgebraicInProof_138 (IntermediateField.adjoin C B) L' hle
    exact haveIFiniteDimensional_5 (intermediateFieldInProof_116 (L := L') (intermediateFieldInProof_116 (L := zilberPinkHeightsIdentity) hfg)) inferInstance

theorem existsIntermediateFieldCharZero (h1a : CharZeroIntermediateFieldCondition_34) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (zilberPinkHeightsIdentity : IntermediateField C K) (_ : CharZero zilberPinkHeightsIdentity) (ddImpl : Derivation zilberPinkHeightsIdentity K K),
      (∀ y ∈ A, y ≠ x → ddImpl y = 0) ∧ ddImpl x = 1 ∧ IsogenyEstimates.M.UltrafilterTendstoTendstoCharZero x ddImpl x := by
  obtain ⟨zilberPinkHeightsIdentity, hsub, htrImpl, hfin, hfg'⟩ := transcendentalInclusion hfg A hA x hx
  haveI hcz : CharZero zilberPinkHeightsIdentity :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨ddImpl, hdd⟩ := h1a zilberPinkHeightsIdentity K hfg' x htrImpl
  refine ⟨zilberPinkHeightsIdentity, hcz, ddImpl, fun y hy hyx => ?_, hdd, htrImpl, hfin, by rw [hdd]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ zilberPinkHeightsIdentity := hsub ⟨hy, hyx⟩
  have := ddImpl.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem oneBound_381 {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : setTrdeg C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : setTrdeg C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : setTrdeg C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end algebraicIndepOn_7

end SubsetSdiffUnionPairEqSingletonTheory

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section algebraicIndepOn_5

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrixEqPow_33 (t s r : K) (y : Fin 3 → K) :
    (matrixInProof_454 t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [matrixInProof_454, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem matrixIdentity_947 (lamInProof_81 : CharZeroMatrixCondition_6) (lamInProof_82 : CharZeroCondition_10) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    matrixInProof_829 θ t s r i k 0 2 =
      (s i)⁻¹ * (matrixInProof_454 (t k) (s k) (r k) *ᵥ (matrixInProof_705 θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have hdetImpl : IsUnit (matrixInProof_454 (t i) (s i) (r i)).det := by
    rw [lamInProof_81 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ hdetImpl
  have hw := lamInProof_82 K (t i) (s i) (r i) hsi
  have hN : (matrixInProof_454 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (matrixInProof_454 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold matrixMulVec_4
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have e3Impl : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [e3Impl, Matrix.mulVec_smul, h1]
  have hcol : matrixInProof_829 θ t s r i k 0 2 = (matrixInProof_829 θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, matrixInProof_829, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem finsuppNeZero_2 : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem linearMapToMatrix_4 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem notAlgebraicIndepOnIdeal (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (tiImpl idealInProof_2 : K) (mulIdentity_19 : Transcendental C idealInProof_2)
    (hNeInProof : tiImpl ≠ idealInProof_2)
    (hrel : (matrixInProof_705 θ *ᵥ ![tiImpl ^ 2, -2 * tiImpl, 1]) 0 + idealInProof_2 * (matrixInProof_705 θ *ᵥ ![tiImpl ^ 2, -2 * tiImpl, 1]) 1 +
      idealInProof_2 ^ 2 * (matrixInProof_705 θ *ᵥ ![tiImpl ^ 2, -2 * tiImpl, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({tiImpl, idealInProof_2} : Set K) := by
  intro hind
  have hnot : tiImpl ∉ ({idealInProof_2} : Set K) := hNeInProof
  obtain ⟨_, htrImpl⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at htrImpl
  let φ : Fin 3 → K := fun a => matrixInProof_705 θ 0 a + idealInProof_2 * matrixInProof_705 θ 1 a + idealInProof_2 ^ 2 * matrixInProof_705 θ 2 a
  have hmem : ∀ (j a : Fin 3), matrixInProof_705 (K := K) θ j a ∈ Algebra.adjoin C ({idealInProof_2} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have hAEStronglyMeasurableEqBy : idealInProof_2 ∈ Algebra.adjoin C ({idealInProof_2} : Set K) := Algebra.subset_adjoin rfl
  have hAdjoinEqBy : ∀ a, φ a ∈ Algebra.adjoin C ({idealInProof_2} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem hAEStronglyMeasurableEqBy (hmem 1 a))) (mul_mem (pow_mem hAEStronglyMeasurableEqBy 2) (hmem 2 a))
  have hEvalIdentity_2 : φ 0 * tiImpl ^ 2 + (-2 * φ 1) * tiImpl + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have hElimMembership : ∀ j, b j ∈ Algebra.adjoin C ({idealInProof_2} : Set K) := by
    intro j
    fin_cases j
    · exact hAdjoinEqBy 0
    · exact neg_mem (add_mem (hAdjoinEqBy 1) (hAdjoinEqBy 1))
    · exact hAdjoinEqBy 2
  let a : Fin 3 → Algebra.adjoin C ({idealInProof_2} : Set K) := fun j => ⟨b j, hElimMembership j⟩
  let p : Polynomial (Algebra.adjoin C ({idealInProof_2} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hConstantCoeffEqZero : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval idealInProof_2 q = φ 0 := by
      simp [q, φ, matrixInProof_705, hΘ]
      ring
    have hq0Impl : q = 0 := by
      by_contra hq0Impl
      exact mulIdentity_19 ⟨q, hq0Impl, hq.trans hConstantCoeffEqZero⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) hq0Impl
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) hq0Impl
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) hq0Impl
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply finsuppNeZero_2 (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← linearMapToMatrix_4]; exact c0
    · rw [← linearMapToMatrix_4]; exact c1
    · rw [← linearMapToMatrix_4]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval tiImpl p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * tiImpl ^ 2 + -(φ 1 + φ 1) * tiImpl + φ 2 = 0
    linear_combination hEvalIdentity_2
  exact htrImpl ⟨p, hp0, heval⟩

theorem matrixInProof_932 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : matrixInProof_705 (K := K) θ ≠ 0 := by
  intro h
  have e := matrixInProof_813 (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply finsuppNeZero_2 (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end algebraicIndepOn_5

end SubsetSdiffUnionPairEqSingletonTheory

open SubsetSdiffUnionPairEqSingletonTheory Matrix in
theorem matrixIdentityAlgebraicIndepOn (h1a : CharZeroIntermediateFieldCondition_34) (lamInProof_81 : CharZeroMatrixCondition_6) (lamInProof_82 : CharZeroCondition_10) (proofInProof : CharZeroDerivationCondition_21) : SubmoduleCondition_9 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs hU i k _ θ hθ submoduleInProof_683
  classical
  have hderImpl := matrixIdentity_1181 lamInProof_81 proofInProof hs hU i k θ hθ submoduleInProof_683
  have hAlgebraicIndepOnIdentity : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendentalInProof_29 i)
  constructor
  · apply oneBound_381
    intro htne hind
    obtain ⟨zilberPinkHeightsIdentity, _, ddImpl, _, _, hsetImpl⟩ :=
      existsIntermediateFieldCharZero h1a hs.fg {l i} hAlgebraicIndepOnIdentity (l i) rfl (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
    have hM2 := IsogenyEstimates.M.adjoinInProof zilberPinkHeightsIdentity K (l i) ddImpl (l i) (l k) hsetImpl (hs.hValueNeZero_13 k) (hs.hOneDistinct k)
      (matrixInProof_829 θ t s r i k) (hderImpl (ddImpl.restrictScalars C))
    rw [matrixIdentity_947 lamInProof_81 lamInProof_82 θ t s r i k (hs.valueNeZero_33 i), matrixEqPow_33] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.valueNeZero_33 i))
    have hEvalIdentity_2 := (div_eq_zero_iff.mp hrel).resolve_right (hs.valueNeZero_33 k)
    exact notAlgebraicIndepOnIdeal θ (t i) (t k) (hs.transcendentalInProof_33 k) htne hEvalIdentity_2 hind
  · apply oneBound_381
    intro hFinsuppDistinct_2 hind
    obtain ⟨zilberPinkHeightsIdentity, _, ddImpl, hkill, hHkill, hsetImpl⟩ :=
      existsIntermediateFieldCharZero h1a hs.fg {l i, l k} hind (l k) (by simp) (hs.hValueNeZero_13 k) (hs.hOneDistinct k)
    have hli : ddImpl (l i) = 0 := hkill (l i) (by simp) hFinsuppDistinct_2
    have hE := hderImpl (ddImpl.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, hHkill, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (matrixInProof_454 (t k) (s k) (r k)).det := by
      rw [lamInProof_81 K (t k) (s k) (r k) (hs.valueNeZero_33 k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hLe_76 : IsUnit (matrixInProof_454 (t i) (s i) (r i)).det := by
      rw [lamInProof_81 K (t i) (s i) (r i) (hs.valueNeZero_33 i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => matrixInProof_829 θ t s r i k a c) ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      have hXIdentity_4 : matrixInProof_829 θ t s r i k = 0 := by
        ext a c
        exact congrFun (hallImpl c) a
      apply matrixInProof_932 (K := K) θ
      have e : (matrixInProof_454 (t k) (s k) (r k))⁻¹ * matrixInProof_829 θ t s r i k * matrixInProof_454 (t i) (s i) (r i) =
          matrixInProof_705 θ := by
        rw [matrixInProof_829, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLe_76, Matrix.mul_one]
      rw [← e, hXIdentity_4, Matrix.mul_zero, Matrix.zero_mul]
    apply IsogenyEstimates.M.coeffXMulAdjoin zilberPinkHeightsIdentity K (l k) ddImpl (l k) hsetImpl _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show ddImpl (matrixInProof_829 θ t s r i k a c) -
      ddImpl (l k) * (IsogenyEstimates.M.matrixInProof_135 (l k) *ᵥ fun a => matrixInProof_829 θ t s r i k a c) a = 0
    rw [e, hHkill, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end UnlikelyIntersections.S

namespace UnlikelyIntersections.S

namespace SubsetSdiffUnionPairEqSingletonTheory

section NumberFieldFinrankCondition_7

open Matrix

theorem colIdentityEqZero {R : Type} [CommRing R] (p : Fin 3 → R) : colIdentity p p = 0 := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_13 {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    colIdentity (a • x + b • y) (c • x + d • y) = (a * d - b * c) • colIdentity x y := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_32 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : colIdentity (c • p) q = c • colIdentity p q := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityIdentity_37 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : colIdentity p (c • q) = c • colIdentity p q := by
  funext j; fin_cases j <;> simp [colIdentity] <;> ring

theorem colIdentityDistinct {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (hbrImpl : ∀ p ∈ P, ∀ p' ∈ P, colIdentity p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, colIdentity p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, colIdentity p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [colIdentity]
    · obtain ⟨q, hq, hq0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, hq0Impl, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b hAlgebraMapNeHv
      by_contra hNeInProof
      apply hq
      rcases not_and_or.mp hNeInProof with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left hAlgebraMapNeHv
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, colIdentityIdentity_32, colIdentityEqZero, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right hAlgebraMapNeHv
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, colIdentityIdentity_37, colIdentityEqZero, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (hbrImpl p1 hp1 p2 hp2)
    refine ⟨colIdentity p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [colIdentityIdentity_13]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem algebraMapIdentity_299 (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end NumberFieldFinrankCondition_7

end SubsetSdiffUnionPairEqSingletonTheory

open SubsetSdiffUnionPairEqSingletonTheory Matrix in
theorem pushNegSubmodule (h1a : CharZeroIntermediateFieldCondition_34) (lamInProof_81 : CharZeroMatrixCondition_6) (proofInProof : CharZeroDerivationCondition_21) (lamInProof_97 : CharZeroIsAlgClosedCondition_89) : NumberFieldFinrankCondition_7 := by
  intro C K _ _ _ _ _ _ ι _ t l s r DsImpl hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (submoduleInProof_34 C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have hColIdentityEqBy : ∀ p ∈ P, ∀ p' ∈ P, colIdentity p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, hvImpl, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨colIdentity_4 u v, lamInProof_97 C K ι t l s r DsImpl hs u hu v hvImpl, rfl⟩
  obtain ⟨q0, hq0Impl, hnorm⟩ := colIdentityDistinct P hP hColIdentityEqBy
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have fIdentity : ∀ v ∈ submoduleInProof_358 C t l s r, ∃ c : K, colIdentity (v i) Q = c • Q := by
    intro v hvImpl
    rw [hU] at hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show colIdentity (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, colIdentityEqAlgebraMap, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, colIdentityEqZero_3, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, colIdentityIdentity_42, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, colIdentityIdentity_23, h1, smul_smul]⟩
  have hAlgebraicIndepOnIdentity : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendentalInProof_29 i)
  obtain ⟨zilberPinkHeightsIdentity, _, ddImpl, _, hHkill, hsetImpl⟩ :=
    existsIntermediateFieldCharZero h1a hs.fg {l i} hAlgebraicIndepOnIdentity (l i) rfl (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
  set δ := ddImpl.restrictScalars C
  obtain ⟨c, hc⟩ := fIdentity (stdInProof_3 t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := matrixInProof_454 (t i) (s i) (r i)
  set n := M *ᵥ Q
  have hdetImpl : IsUnit M.det := by
    rw [lamInProof_81 K (t i) (s i) (r i) (hs.valueNeZero_33 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hn0Impl : n ≠ 0 := by
    intro h0
    apply hq0Impl
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ hdetImpl, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => ddImpl (n a)) = IsogenyEstimates.M.matrixInProof_135 (l i) *ᵥ n + c • n := by
    have e1 := algebraMapIdentity_299 δ M q0
    have e2 := proofInProof C K (t i) (l i) (s i) (r i) δ (hs.valueNeZero_33 i) (hs.hValueNeZero_13 i) (hs.hOneDistinct i)
    have hMapAlgebraMapIdentity : δ (l i) = 1 := hHkill
    change (fun a => δ (n a)) = _
    rw [e1, e2, hMapAlgebraMapIdentity, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      matrixEqColIdentity]
    have hω : stdInProof_3 t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, IsogenyEstimates.M.matrixInProof_256 ddImpl (l i) n a 1 = c * IsogenyEstimates.M.matrixInProof_256 ddImpl (l i) n a 0 := by
    intro a
    show ddImpl (n a) - ddImpl (l i) * (IsogenyEstimates.M.matrixInProof_135 (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, hHkill]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply IsogenyEstimates.M.coeffXMulAdjoin zilberPinkHeightsIdentity K (l i) ddImpl (l i) hsetImpl n hn0Impl
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end UnlikelyIntersections.S
