module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section Change
variable {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem matrixEqMul_19 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrixInProof_10 a q (e.up π) = a * q (e.up π) := by
  simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]

theorem matrixIdentity_190 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrixInProof_10 a q (e.lo π) = q (e.lo π) / a := by
  simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.lo]

theorem matrixEqInr_2 (a : ℕ) (q : σ → ℕ) (i : rInProof_4) : e.matrixInProof_10 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [InjectiveElimCondition.matrixInProof_10]

theorem expIdentity_8 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.boxInProof_8 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [InjectiveElimCondition.ex, InjectiveElimCondition.up]

theorem mulEqComap {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.boxInProof_2 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [InjectiveElimCondition.ex, InjectiveElimCondition.lo]

theorem inrIdentity_23 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (i : rInProof_4) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [InjectiveElimCondition.ex]

end Change

section xInProof_20
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem zModValLtLt {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.boxInProof_2 a X' π < q (e.lo π) := by
  obtain ⟨ha1Impl, hdivImpl⟩ := ha
  obtain ⟨m, hm⟩ := hdivImpl π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (matrixIdentity_190 e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold InjectiveElimCondition.boxInProof_2
  rw [hm]
  nlinarith

theorem injectiveInProof_83 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.boxInProof_2 a X' π = e.boxInProof_2 a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [mulEqComap, mulEqComap] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (zModValLtLt e ha X' π), ZMod.val_natCast_of_lt (zModValLtLt e ha X'' π)] at h2
  have ha1Impl : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold InjectiveElimCondition.boxInProof_2 at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ ha1Impl
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ ha1Impl
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div ha1Impl, Nat.mul_add_div ha1Impl, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have hvalImpl : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [expIdentity_8, expIdentity_8] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.matrixInProof_10 a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (matrixEqMul_19 e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold InjectiveElimCondition.boxInProof_8 at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.boxInProof_2 a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have l2Impl := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l2Impl)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [inrIdentity_23, inrIdentity_23] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (matrixEqInr_2 e a q i)
      have l2Impl := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (matrixEqInr_2 e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt l2Impl] at h2
  funext α
  exact ZMod.val_injective _ (hvalImpl α)

end xInProof_20

section xInProof_18
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem matrixEqProd_4 {q : σ → ℕ} {a : ℕ} (ha : e.SignIdentityWittVectorCondition a q) : ∏ α, e.matrixInProof_10 a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.matrixInProof_10 a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, matrixEqMul_19, matrixIdentity_190]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => matrixEqInr_2 e a q i

theorem bijectiveInProof_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injectiveInProof_83 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact matrixEqProd_4 e ha

end xInProof_18

section xInProof_17
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem mvPolynomialEqZMod {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvPolynomialInProof_92 e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [mvPolynomialInProof_92, InjectiveElimCondition.up]

theorem mvPolynomialEqZMod_2 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvPolynomialInProof_92 e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [mvPolynomialInProof_92, InjectiveElimCondition.lo]

theorem mvPolynomialEqInr_2 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : rInProof_4) :
    mvPolynomialInProof_92 e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [mvPolynomialInProof_92]

theorem mvPolynomialIdentity_52 {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    mvPolynomialInProof_92 e i c' (mvPolynomialInProof_92 e i c b) = mvPolynomialInProof_92 e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [mvPolynomialInProof_92, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [mvPolynomialInProof_92]

theorem bIdentity_3 {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : mvPolynomialInProof_92 e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [mvPolynomialInProof_92, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [mvPolynomialInProof_92]

theorem injectiveMvPolynomial_6 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (mvPolynomialInProof_92 e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (mvPolynomialInProof_92 e i (-c)) h
  rwa [mvPolynomialIdentity_52, mvPolynomialIdentity_52, add_neg_cancel, bIdentity_3, bIdentity_3] at this

theorem mvPolynomialIdentity_651 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.matrixInProof_10 a Q)) (c : Box (e.matrixInProof_10 a q)) (π : Pl) :
    artinLSeries_35 e a (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) c π = artinLSeries_34 e a b c π := by
  unfold artinLSeries_35 artinLSeries_34
  rw [mvPolynomialEqZMod]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold zMod_2
  have hN : e.matrixInProof_10 a Q (e.up π) = a * Q (e.up π) := matrixEqMul_19 e a Q π
  have hc : (c (e.up π)).val < e.matrixInProof_10 a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (matrixEqMul_19 e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.matrixInProof_10 a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.matrixInProof_10 a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end xInProof_17

section xInProof_19
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem mvPolynomialEqZMod_3 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.matrixInProof_10 a Q)) (c : Box (e.matrixInProof_10 a q)) :
    mvPolynomialInProof_92 e 1 (fun π => -artinLSeries_35 e a (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) c π)
      (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) = zMod_2 b c := by
  have h : (fun π => -artinLSeries_35 e a (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) c π) = -artinLSeries_34 e a b c := by
    funext π
    rw [mvPolynomialIdentity_651 e ha hq]
    rfl
  rw [h, mvPolynomialIdentity_52, add_neg_cancel, bIdentity_3]

theorem bijectiveGt {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => zMod_2 b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [zMod_2] using this

theorem bijectiveGtMvPolynomial {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (c : Box (e.matrixInProof_10 a q)) :
    Function.Bijective fun b : Box (e.matrixInProof_10 a Q) => mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have hupImpl : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [mvPolynomialEqZMod, mvPolynomialEqZMod] at this
    simpa [zMod_2] using this
  have hκ : artinLSeries_34 e a b c = artinLSeries_34 e a b' c := by
    funext π
    simp [artinLSeries_34, hupImpl π]
  rw [hκ] at h
  exact (bijectiveGt c).1 (injectiveMvPolynomial_6 e 1 _ h)

theorem boxEqZMod_2 {Q q : σ → ℕ} {a : ℕ} (b : Box (e.matrixInProof_10 a Q)) (c : Box (e.matrixInProof_10 a q)) :
    e.boxInProof_4 (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) = zMod_2 (e.boxInProof_4 b) (e.boxInProof_4 c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.BoxCondition_3 (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.boxInProof_4 (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) (e.up π) =
        zMod_2 (e.boxInProof_4 b) (e.boxInProof_4 c) (e.up π)
      simp only [InjectiveElimCondition.boxInProof_4, hn, if_false, mvPolynomialEqZMod, zMod_2]
      simp
    · have hl : e.BoxCondition_3 (e.lo π) := ⟨π, rfl⟩
      show e.boxInProof_4 (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) (e.lo π) =
        zMod_2 (e.boxInProof_4 b) (e.boxInProof_4 c) (e.lo π)
      simp [InjectiveElimCondition.boxInProof_4, hl, zMod_2]
  · have hn : ¬ e.BoxCondition_3 (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [InjectiveElimCondition.boxInProof_4, hn, mvPolynomialEqInr_2, zMod_2]

theorem zModIdentity_116 {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.mvPowerSeries_5 (zMod_2 b c) = zMod_2 (e.mvPowerSeries_5 b) (e.mvPowerSeries_5 c) := by
  funext α
  by_cases h : e.BoxCondition_3 α <;> simp [InjectiveElimCondition.mvPowerSeries_5, h, zMod_2]

end xInProof_19

end ArtinLSeries.BoxShearEstimates.BoxStTheory
