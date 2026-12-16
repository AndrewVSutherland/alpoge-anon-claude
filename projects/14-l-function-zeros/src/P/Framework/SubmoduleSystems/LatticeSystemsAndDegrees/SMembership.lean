module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.StrictSupLeSupRightTheory
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem xLeY_3 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.relBound_3 (hX n) Y).trans (T.relBound _ (hY n))

theorem tendstoGtRel_19 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.relLeENNReal _ _ X

theorem tendstoBound_16 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem tendstoBound_18 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem relDistinct_4 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.subInProof φ S) (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  T.relDistinct ⟨_, hSMem φ hS⟩ ⟨_, hSMem_2 φ⟩

theorem addIdentity_608 (n : ℕ) (S : T.Sub ι) : T.subInProof (n + 1 : ℕ) S ⊔ T.scale n (T.o.pow ι) = T.subInProof n S :=
  supAssocSupEqRightEq_2 (by exact_mod_cast n.le_succ) S

theorem tendstoBound_22 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.subInProof n S ≤ T.subInProof n (A k)) ∧
      Tendsto (fun k => T.rel (T.subInProof n (A k)) (T.subInProof n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendstoBound_16 (A := fun k => T.subInProof n (A k)) (fun k => hSMem _ (hA k))
    (fun k l h => supLeSupRightLe _ (anti h)) (relDistinct_4 n (hA 0)) fun k =>
      T.relBound _ (leSupRightLe_4 _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.scale n (T.o.pow ι) := by
    have hs := by simpa only [addIdentity_608] using tendstoGtRel_19 (hlim (n + 1)) (T.scale n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.scale n (T.o.pow ι) ≤ T.subInProof n (A k) :=
      addIdentity_608 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (xLeY_3 (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (xLeY_3 (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.subInProof n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem tendstoBound_25 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.subInProof n (A k) ≤ T.subInProof n S) ∧
        Tendsto (fun k => T.rel (T.subInProof n S) (T.subInProof n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendstoBound_18 (A := fun k => T.subInProof n (A k)) (fun k => hSMem _ (hA k))
    (fun k l h => supLeSupRightLe _ (mono h)) (relDistinct_4 n hU) fun k =>
      (T.relBound_3 (supLeSupRightLe _ (hAU k)) _).trans (T.relBound _ (leSupRightLe_4 _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.scale n (T.o.pow ι) := by
    have hs := by simpa only [addIdentity_608] using tendstoGtRel_19 (hlim (n + 1)) (T.scale n (T.o.pow ι))
    have le k : T.subInProof n (A k) ≤ L (n + 1) ⊔ T.scale n (T.o.pow ι) :=
      addIdentity_608 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (xLeY_3 (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (xLeY_3 (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.subInProof n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem sIdentity_39 {s : Set (T.Sub ι)} (h : T.SubCondition_4 s S) : T.subInProof_56 s = S := by
  have e : ∃ S, T.SubCondition_4 s S := ⟨S, h⟩
  simp only [ClosedSubmoduleSystem.subInProof_56, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem sIdentity_25 {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) : T.subInProof_81 s = S := by
  have e : ∃ S, T.SubSubConditionCondition s S := ⟨S, h⟩
  simp only [ClosedSubmoduleSystem.subInProof_81, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem subConditionGtRel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.SubCondition_4 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendstoBound_22 (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => sBound hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact sBound hS (hA t) fun n =>
      ((isAdmissibleReflLe _ S).trans ((hle n).1 ⌈t⌉₊)).trans (supLeSupRightLe _ (anti (Nat.le_ceil t)))
  · exact xLeY_3 (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (isAdmissibleReflLe _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.relBound_3 ((anti (Nat.floor_le ht)).trans (isAdmissibleReflLe _ _)) _).trans
      (T.relBound _ (shiftMonotoneLe (Nat.le_ceil φ) S))

theorem rangeGtRel_3 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.SubSubConditionCondition (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendstoBound_25 (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => sBound hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact sBound (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (isAdmissibleReflLe _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact xLeY_3 (A := fun _ => _) (hle n).2 (fun _ => isAdmissibleReflLe _ _)
      fun k => supLeSupRightLe _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.relBound _
      ((supLeSupRightLe _ (mono (Nat.floor_le t.2))).trans (shiftMonotoneLe (Nat.le_ceil φ) _))).trans
      (T.relBound_3 (isAdmissibleReflLe _ S) _)

theorem relDistinct_3 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (hSMem 0 hS)).1 (T.relBound_3 (isAdmissibleReflLe 0 S) _)

theorem sMembership_11 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := tendstoBound_16 (A := fun n : ℕ => T.subInProof n S) (fun n => hSMem _ hS)
    (fun m n h => shiftMonotoneLe (Nat.cast_le.2 h) S) h fun n =>
      (T.relBound _ (isAdmissibleReflLe _ S)).trans <| (T.relIdentity_7 _ S).le.trans <|
        T.relBound_3 (T.scale_le _ (Nat.cast_nonneg 0) _ (T.L_le_C ι (T.pow_mem ι))) S
  exact le_antisymm (sBound (T.L_le_C ι hB) hS hBS)
    (xLeY_3 (B := fun _ => B) hlim (fun _ => isAdmissibleReflLe _ S) fun _ => le_rfl) ▸ hB

end ArithmeticProofFramework.StrictSupLeSupRightTheory
