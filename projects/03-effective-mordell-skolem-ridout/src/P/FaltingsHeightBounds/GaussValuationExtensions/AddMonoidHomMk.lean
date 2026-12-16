module
public import P.FaltingsHeightBounds.GaussValuationExtensions.HEven2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace AddSubgroupBijectiveCondition
open ExpConditionCondition_3

variable {g : ℕ}

def mvPolynomialEqEval (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def idealInclusion (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : GenElimCondition g M := fun j => (n j : ZMod (M ^ 2))

theorem conjIdentityIdentity_3 (l q q' : Fin g ⊕ Fin g → ℚ) : conjIdentity l (q + q') = conjIdentity l q + conjIdentity l q' := by
  unfold conjIdentity
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem conjIdentityIdentity_22 (l q : Fin g ⊕ Fin g → ℚ) : conjIdentity l (-q) = -conjIdentity l q := by
  unfold conjIdentity
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def addSubgroupInProof_66 (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (GenElimCondition g M) where
  carrier := {a | ∃ n, idealInclusion M n = a ∧ mvPolynomialEqEval M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [idealInclusion], by convert P.zero_mem using 1; funext j; simp [mvPolynomialEqEval]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [idealInclusion], by convert P.add_mem hn hn' using 1; funext j; simp [mvPolynomialEqEval, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [idealInclusion], by convert P.neg_mem hn using 1; funext j; simp [mvPolynomialEqEval, neg_div]⟩

theorem addIdentity_1192 {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : idealInclusion M n = idealInclusion M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, mvPolynomialEqEval M n = mvPolynomialEqEval M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have hM0Impl : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [mvPolynomialEqEval, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem idealInclusionIff_5 {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    idealInclusion M n ∈ addSubgroupInProof_66 M P ↔ mvPolynomialEqEval M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := addIdentity_1192 hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem addSubgroupInProof_4 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = mvPolynomialEqEval M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = mapsToIdentity τ q) : IdealSpanCondition τ M Q (addSubgroupInProof_66 M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (idealInclusionIff_5 hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨mvPolynomialEqEval M n, (idealInclusionIff_5 hM hP).1 hn, rfl⟩

def addMonoidHomMk_18 (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (mapsToIdentity τ) (elimEqAdd τ)

public theorem hEvenHaveI : FilterConditionCondition_18 := by
  intro hEqInProof_38 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT realInProof_47 hAevalIdentity_61
  obtain ⟨-, -, -, -, hinj, -⟩ := hEqInProof_38 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have hM0Impl : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let addSubgroupComapInProof : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (addMonoidHomMk_18 τ)
  have hint : ∀ q ∈ addSubgroupComapInProof, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := realInProof_47 _ hq
    refine ⟨k, hinj ?_⟩
    change mapsToIdentity τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have hMulIdentity_226 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ addSubgroupComapInProof := fun k => hAevalIdentity_61 _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ addSubgroupComapInProof, ∃ k : ℤ, conjIdentity l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [conjIdentity]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [conjIdentityIdentity_3, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [conjIdentityIdentity_22, hk]; push_cast; ring⟩ }
  have hMulEqBy_142 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [conjIdentity]⟩
  have hHEven_3 : ∀ q ∈ addSubgroupComapInProof, ∃ n, q = mvPolynomialEqEval M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [mvPolynomialEqEval]; field_simp⟩
  have hHEven_2 : ∀ q ∈ PD, ∃ n, q = mvPolynomialEqEval M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (hMulIdentity_226 (Pi.single (Sum.inr i) 1))
        have e : conjIdentity (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [conjIdentity, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (hMulIdentity_226 (Pi.single (Sum.inl i) 1))
        have e : conjIdentity (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [conjIdentity, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [mvPolynomialEqEval]; rw [← hc j]; field_simp⟩
  refine ⟨addSubgroupInProof_66 M addSubgroupComapInProof, addSubgroupInProof_66 M PD, ⟨?_, ?_⟩, addSubgroupInProof_4 hM τ hMulIdentity_226 hHEven_3 _ ?_,
    addSubgroupInProof_4 hM τ hMulEqBy_142 hHEven_2 _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (mapsToIdentity τ (mvPolynomialEqEval M n))).1 (realInProof_47 _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [mvPolynomialEqEval] at h3
      rw [div_left_inj' hM0Impl] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, idealInclusion M n = m := ⟨hEvenInProof m, zModEqA_4 m⟩
    rw [idealInclusionIff_5 hM hMulEqBy_142]
    constructor
    · rintro hD a ⟨sumLeMul, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have hAbvIdentity : sumLeMul = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [mvPolynomialEqEval] at h3
        rw [div_eq_iff hM0Impl] at h3
        have h4 : (sumLeMul j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst hAbvIdentity
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : idealInclusion M (fun j => (M : ℤ) * l j) ∈ addSubgroupInProof_66 M addSubgroupComapInProof :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [mvPolynomialEqEval]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, hZcLeLog_2⟩ => hZcLeLog_2 ▸ hq⟩
    obtain ⟨k, hk⟩ := realInProof_47 z hz
    exact ⟨_, show mapsToIdentity τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end AddSubgroupBijectiveCondition
end Arithmetic.AbelianHeights.Dual
