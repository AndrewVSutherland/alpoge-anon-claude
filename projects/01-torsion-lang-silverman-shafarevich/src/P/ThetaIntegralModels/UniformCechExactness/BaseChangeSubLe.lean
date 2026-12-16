module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

@[expose] public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

theorem cardInProof_102 (hacyc : LinearOrderCardCondition_4.{u}) (hdiff : LinearOrderCondition_2.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (q : ℕ) (m : ℤ)
    (htwImpl : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.RankFilterCardCondition q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have hzeroImpl : filterCard_2 c = 0 := by
    funext J
    by_contra hJImpl
    have := ((hdiff ι B _ _ (C.rankInProof q m) c).1 hc).card_eq J (by simpa using hJImpl)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, tendstoInProof_16, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.rankInProof q m) c hc hhom hzeroImpl
    (fun _ l => by simp only [rankInProof]; linarith [htwImpl l])
  refine ⟨b, 0, hb, tendstoInProof_16, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, rankInProof_2]

theorem keyCard_2 (hstepImpl : LinearOrderCardCondition.{u}) (hacyc : LinearOrderCardCondition_4.{u})
    (hdiff : LinearOrderCondition_2.{u}) : LinearOrderCardCondition_5.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex htwImpl
  have key : ∀ s k, k + s = Fintype.card ι - n → C.RankFilterCardCondition k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact cardInProof_102 hacyc hdiff C _ m (by simpa using htwImpl)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact hstepImpl ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem twistLtCard {ι B : Type u} [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem subLe_3 (h : LinearOrderCardCondition_5.{u}) : LinearOrderCardCondition_2.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := twistLtCard C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem baseChangeSubLe (h : LinearOrderCardCondition_5.{u}) : LinearOrderCardCondition_3.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := twistLtCard C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.baseChangeImpl φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end Arithmetic.AbelianHeights.UniformCechExactness
