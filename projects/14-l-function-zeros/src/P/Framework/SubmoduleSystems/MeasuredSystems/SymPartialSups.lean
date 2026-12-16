module

public import P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendstoLimUnder (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limUnderFilter (A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (SubmoduleSystem.subInProof_52 A i) (SubmoduleSystem.subInProof_52 B i)

theorem tendstoGtRel_9 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limUnderFilter 𝒰 M (SubmoduleSystem.productSubmodulesSub S) (SubmoduleSystem.productSubmodulesSub T))) := by
  simpa only [limUnderFilter, SubmoduleSystem.sIdentity_10] using tendstoLimUnder 𝒰 fun i => (M i).rel (S i) (T i)

private theorem aIdentity_143 {A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (SubmoduleSystem.subInProof_52 A i) (SubmoduleSystem.subInProof_52 B i)) 𝒰 (𝓝 a)) :
    limUnderFilter 𝒰 M A B = a :=
  tendsto_nhds_unique (tendstoLimUnder 𝒰 _) h

private theorem sizeLePow_5 {A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι} (h : A ≤ B) :
    SubmoduleSystem.subInProof_52 A ≤ SubmoduleSystem.subInProof_52 B :=
  SubmoduleSystem.iffSubIffSub.1 (by rwa [SubmoduleSystem.aIdentity_11, SubmoduleSystem.aIdentity_11])

theorem submoduleSystemGt_6 : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (limUnderFilter 𝒰 M) where
  relEqZero h := aIdentity_143 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).rel_eq_zero_of_le (sizeLePow_5 M h i)).symm
  hRelIdentity A B := by
    rw [← SubmoduleSystem.aIdentity_11 A, ← SubmoduleSystem.aIdentity_11 B, ← SubmoduleSystem.mapInfSubEq]
    simp only [limUnderFilter, SubmoduleSystem.sIdentity_10, Pi.inf_apply, MeasuredSubmoduleSystem.rel_inf]
  rel_add hCB hBA := aIdentity_143 𝒰 M <| ((tendstoLimUnder 𝒰 _).add (tendstoLimUnder 𝒰 _)).congr
    fun i => ((M i).rel_add (sizeLePow_5 M hCB i) (sizeLePow_5 M hBA i)).symm
  rel_map t A B := by
    rw [← SubmoduleSystem.aIdentity_11 A, ← SubmoduleSystem.aIdentity_11 B, ← SubmoduleSystem.subTheoreGt, ← SubmoduleSystem.comapSubmoduleIdentity_9, ← SubmoduleSystem.mapSupSubEq]
    simp only [limUnderFilter, SubmoduleSystem.sIdentity_10, Pi.sup_apply, MeasuredSubmoduleSystem.rel_map]

abbrev pre : MeasuredSubmoduleSystem.{u} R :=
  MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (limUnderFilter 𝒰 M) (submoduleSystemGt_6 𝒰 M)

def sym (N : MeasuredSubmoduleSystem.{u} R) (A B : N.toSubmoduleSystem.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem symBound_6 (N : MeasuredSubmoduleSystem.{u} R) (A B C : N.toSubmoduleSystem.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.relBound_2 A B C) (N.relBound_2 C B A)).trans_eq (by ring)

theorem tendstoGtSym_2 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub S) (SubmoduleSystem.productSubmodulesSub T))) :=
  (tendstoGtRel_9 𝒰 M S T).add (tendstoGtRel_9 𝒰 M T S)

theorem symBound_4 {N : MeasuredSubmoduleSystem.{u} R} {T : ℕ → N.toSubmoduleSystem.Sub ι} {B : N.toSubmoduleSystem.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (symBound_6 N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem symBound_5 {N : MeasuredSubmoduleSystem.{u} R} (T : ℕ → N.toSubmoduleSystem.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.IsComplete) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).existsLimSig T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => symBound_4 hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem symBound_3
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete)
    (S : ℕ → ∀ i, (M i).toSubmoduleSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub (S j)) (SubmoduleSystem.productSubmodulesSub (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hscImpl⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((tendstoGtSym_2 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, hm2Impl⟩ := existsFilter_3 𝒰 _ hp
  choose B hB using fun i => symBound_5 (fun n => S n i) hδ (m i)
    (fun htop => hscImpl i fun n => (hm2Impl i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (hm2Impl i n hn).2 j hj)
  exact ⟨SubmoduleSystem.productSubmodulesSub B, fun j => le_of_tendsto (tendstoGtSym_2 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem rangeBoundSym {N : MeasuredSubmoduleSystem.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toSubmoduleSystem.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.IsComplete := by
  refine MeasuredSubmoduleSystem.cauchySeqTendstoConstNhds fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (symBound_6 N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem preInProof_4
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    (pre 𝒰 M).IsComplete :=
  rangeBoundSym ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [SubmoduleSystem.aIdentity_11] using symBound_3 𝒰 M hc (fun n => SubmoduleSystem.subInProof_52 (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [SubmoduleSystem.aIdentity_11] using hA)

theorem surjectiveEqRel
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) (φ.app ι (SubmoduleSystem.productSubmodulesSub T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := MeasuredSubmoduleSystem.surjectiveEqRel (pre 𝒰 M) (preInProof_4 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ tendstoGtRel_9 𝒰 M S T⟩

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
