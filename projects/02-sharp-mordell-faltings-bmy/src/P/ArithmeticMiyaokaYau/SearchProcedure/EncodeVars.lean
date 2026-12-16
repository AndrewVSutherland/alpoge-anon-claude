import P.ArithmeticMiyaokaYau.SearchProcedure.ExpLeY
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace EncodeNatEncodeTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem SearchProcedureEncodeCondition.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (hb : b ≤ b') : SearchProcedureEncodeCondition b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def NodePolynomialCondition (subgroupInProof_12 : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ subgroupInProof_12 b

theorem pGt_2 (V : Type) (p : Prop) :
    SearchProcedureEncodeCondition (encode ([[(false, [])]] : List SearchProcedure)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [SearchProcedure.val] at this

theorem notCongrGt {N : List SearchProcedure → List SearchProcedure} (hN : ∀ E x, ¬ArithmeticSearchHeightsCondition E x ↔ ArithmeticSearchHeightsCondition (N E) x) {ExpLieCondition : ℕ → ℕ}
    (encodeInProof_9 : ∀ a b, encode a ≤ b → encode (N a) ≤ ExpLieCondition b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : SearchProcedureEncodeCondition b R) : SearchProcedureEncodeCondition (ExpLieCondition b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, encodeInProof_9 E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem subgroupZModGt_2 {A : List (List SearchProcedure) → List SearchProcedure} (hA : ∀ L x, RangeGetDCondition L x ↔ ArithmeticSearchHeightsCondition (A L) x) {subgroupZMod : ℕ → ℕ}
    (encodeInProof_10 : ∀ a b, encode a ≤ b → encode (A a) ≤ subgroupZMod b) {subgroupInProof_12 : ℕ → ℕ} (subgroupInProof_125 : NodePolynomialCondition subgroupInProof_12)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (hJImpl : Nat.card J ≤ b) (h : ∀ j, SearchProcedureEncodeCondition b (R j)) :
    SearchProcedureEncodeCondition (subgroupZMod (subgroupInProof_12 b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', encodeInProof_10 L _ (subgroupInProof_125 _ L b (by simpa [hL] using hJImpl) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (ArithmeticSearchHeightsCondition (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, ofFnIdentity_3 _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold RangeGetDCondition
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem memPtsEqZero (T : BallEtaleSizedIteratesData) {subgroupInProof_12 : ℕ → ℕ} (subgroupInProof_125 : NodePolynomialCondition subgroupInProof_12) {Z : SearchProcedure → List SearchProcedure}
    (hZImpl : ∀ c x, aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ ArithmeticSearchHeightsCondition (Z c) x) {memPts : ℕ → ℕ}
    (encodeInProof_11 : ∀ a b, encode a ≤ b → encode (Z a) ≤ memPts b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : primrecInProof_2 p ≤ b) : SearchProcedureEncodeCondition (memPts (subgroupInProof_12 (b + (subgroupInProof_12 (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have hl1Impl : expLeY p ≤ b := by unfold primrecInProof_2 at hp; unfold expLeY; omega
  have hdegImpl : p.totalDegree ≤ b := by unfold primrecInProof_2 at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, hmonImpl⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, encodeInProof_11 r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (varsLeTotalDegree p).trans (Nat.mul_le_mul hl1Impl hdegImpl)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans hdegImpl
    have hrlImpl : r.length ≤ b := by
      rw [hlen]
      have := renameBound_2 φ p
      rw [← hf] at this
      exact this.trans hl1Impl
    refine subgroupInProof_125 _ r _ (by omega) fun m hm => ?_
    have hd := hmonImpl m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have hvImpl : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at hvImpl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p hvImpl)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := subgroupInProof_125 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := encodeBound_6 m.1 m.2
    have h4 := encodeLeOne m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (subgroupInProof_12 (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← hZImpl r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (SearchProcedure.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem encodeLePow_3 {subgroupInProof_12 : ℕ → ℕ} (subgroupInProof_125 : NodePolynomialCondition subgroupInProof_12) (E : List SearchProcedure) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : SearchProcedureCarrier_4) ≤ (b + subgroupInProof_12 ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := subgroupInProof_125 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => encodeLePow q b (ht q hq)
  exact (encodeBound_6 E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem powGtElim (S : AddSubmonoidCoeffCondition) {U : SearchProcedureCarrier_4 → List SearchProcedure} (hU : ∀ a x, mvPolynomialInProof_95 a x ↔ ArithmeticSearchHeightsCondition (U a) x) {subgroupInProof_50 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ subgroupInProof_50 b) {subgroupInProof_12 : ℕ → ℕ} (subgroupInProof_125 : NodePolynomialCondition subgroupInProof_12)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : SearchProcedureEncodeCondition b R) :
    SearchProcedureEncodeCondition (subgroupInProof_50 ((b + subgroupInProof_12 ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have existsEqOfNatOfZeroLeSumNonneg : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have hEncode : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (encodeLePow_3 subgroupInProof_125 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (existsEqOfNatOfZeroLeSumNonneg i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, getDElim s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, ofFnIdentity_3 _ _ hi]
      unfold getDElim
      rw [hsi]
      rcases hviImpl : v i with _ | a' | w
      · simp [sf, hviImpl]
      · simp [sf, v', hviImpl]
      · simp only [sf, hviImpl, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← hviImpl]
        exact hza i w hviImpl
    rw [← hU]
    unfold mvPolynomialInProof_95
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (genIff S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := hEncode i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (genIff S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem existsSearchProcedureEncode (S : AddSubmonoidCoeffCondition) {U : SearchProcedureCarrier_4 → List SearchProcedure} (hU : ∀ a x, mvPolynomialInProof_95 a x ↔ ArithmeticSearchHeightsCondition (U a) x) {subgroupInProof_50 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ subgroupInProof_50 b) {subgroupInProof_12 : ℕ → ℕ} (subgroupInProof_125 : NodePolynomialCondition subgroupInProof_12)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : SearchProcedureEncodeCondition b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List SearchProcedure, encode E ≤ subgroupInProof_50 ((b + subgroupInProof_12 ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ ArithmeticSearchHeightsCondition E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (encodeLePow_3 subgroupInProof_125 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, getDElim s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold getDElim
      rw [hs, ofFnIdentity_3 _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold mvPolynomialInProof_95
    exact ⟨fun h => ⟨fun _ => 0, (genIff S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (genIff S (pt z)).1 hz⟩

end EncodeNatEncodeTheory
end Arithmetic.EffectiveFormImpl
