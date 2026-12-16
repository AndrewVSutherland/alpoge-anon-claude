module

public import P.Framework.SubmoduleSystems.MeasuredSystems.Congr

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def tendstoGt (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendstoTendstoGt (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (tendstoGt 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem tendstoGtEqC (c : ℝ≥0∞) : tendstoGt 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) tendsto_const_nhds

theorem tendstoGtIdentity_3 (a b : I → ℝ≥0∞) : tendstoGt 𝒰 (fun i => a i + b i) = tendstoGt 𝒰 a + tendstoGt 𝒰 b :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) ((tendstoTendstoGt 𝒰 a).add (tendstoTendstoGt 𝒰 b))

variable (M : I → MeasuredSubmoduleSystem.{u} R)

def tendstoGtRel_15 {ι : Type} [Fintype ι] (X Y : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι) : ℝ≥0∞ :=
  tendstoGt 𝒰 fun i => (M i).rel (subInProof_52 X i) (subInProof_52 Y i)

section Comp
variable {N : I → SubmoduleSystem.{u} R}

private theorem pIdentity_15 {A : (SubmoduleSystem.productSubmodules N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : productSubmodulesSub S = A) :
    subInProof_52 A = S := by
  subst h; exact sIdentity_10 S

private theorem sizeLePow_5 {A B : (SubmoduleSystem.productSubmodules N).Sub ι} (h : A ≤ B) : subInProof_52 A ≤ subInProof_52 B :=
  iffSubIffSub.1 (by rwa [aIdentity_11, aIdentity_11])

private theorem pIdentityAIdentityEq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) : subInProof_52 (A ⊓ B) = subInProof_52 A ⊓ subInProof_52 B :=
  pIdentity_15 (by rw [mapInfSubEq, aIdentity_11, aIdentity_11])

private theorem pIdentityAIdentityGt (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub ι) (B : (SubmoduleSystem.productSubmodules N).Sub κ) :
    subInProof_52 (A.map t ⊔ B) = fun i => (subInProof_52 A i).map t ⊔ subInProof_52 B i := by
  refine pIdentity_15 ?_
  change productSubmodulesSub ((fun i => (subInProof_52 A i).map t) ⊔ subInProof_52 B) = _
  rw [mapSupSubEq, subTheoreGt, aIdentity_11, aIdentity_11]

private theorem comapSubmoduleIdentity_92 (t : Matrix κ ι R) (B : (SubmoduleSystem.productSubmodules N).Sub κ) :
    subInProof_52 (B.comap t) = fun i => (subInProof_52 B i).comap t :=
  pIdentity_15 (by rw [comapSubmoduleIdentity_9, aIdentity_11])
end Comp

theorem tendstoGtIdentity_2 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    tendstoGtRel_15 𝒰 M (productSubmodulesSub S) (productSubmodulesSub T) = tendstoGt 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [tendstoGtRel_15, sIdentity_10]

theorem submoduleSystemGtRel : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (tendstoGtRel_15 𝒰 M) :=
  ⟨fun h => by simp only [tendstoGtRel_15, fun i => (M i).rel_eq_zero_of_le (sizeLePow_5 h i), tendstoGtEqC],
    fun _ _ => by simp only [tendstoGtRel_15, pIdentityAIdentityEq, Pi.inf_apply, MeasuredSubmoduleSystem.rel_inf],
    fun h h' => by
      simp only [tendstoGtRel_15, ← tendstoGtIdentity_3, fun i => (M i).rel_add (sizeLePow_5 h i) (sizeLePow_5 h' i)],
    fun _ _ _ => by simp only [tendstoGtRel_15, pIdentityAIdentityGt, comapSubmoduleIdentity_92, MeasuredSubmoduleSystem.rel_map]⟩

def ultra : MeasuredSubmoduleSystem.{u} R := .subringLinearMap _ (tendstoGtRel_15 𝒰 M) (submoduleSystemGtRel 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleSystem.{u} R} {Q : MeasuredSubmoduleSystem.{u} R} (φ : M.Hom Q.toSubmoduleSystem)

theorem relGt_9 : SubmoduleSystemRelSubRelMapData_2 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.rel_eq_zero_of_le (φ.mono h), fun _ _ => by simp only [Hom.appIdentity, MeasuredSubmoduleSystem.rel_inf],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.appIdentity_3, Hom.app_map, Hom.app_comap, MeasuredSubmoduleSystem.rel_map]⟩

def StepIciData (X : Q.toSubmoduleSystem.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def submoduleInProof_416 (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], StepIciData φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem submoduleIff_59 [i : Fintype ι] {X : Q.toSubmoduleSystem.Sub ι} : X.1 ∈ submoduleInProof_416 φ ι ↔ StepIciData φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem appInProof_4 (A : M.Sub ι) : StepIciData φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem submoduleInProof_428 : SubmoduleBotMemInfMemBotMemData R Q.W (submoduleInProof_416 φ) := by
  constructor
  · intro ι _
    exact (submoduleIff_59 (X := ⊥)).2 (φ.appEqBot (ι := ι) ▸ appInProof_4 φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (submoduleIff_59 (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendstoGt_2 ha hb).congr fun n => (φ.appIdentity _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (submoduleIff_59 (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendstoGt_11 ha hb).congr fun n => (φ.appIdentity_3 _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (submoduleIff_59 (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (tendstoGt_4 t ha).congr fun n => (φ.app_map t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (submoduleIff_59 (X := Sub.comap t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).comap t, (tendstoGtComapSubmodule t hb).congr fun n => (φ.app_comap t _).symm⟩

def submoduleSystem_18 : SubmoduleSystem.{u} R := .subringLinearMap Q.W (submoduleInProof_416 φ) (submoduleInProof_428 φ)

def submoduleSystem_15 : (submoduleSystem_18 φ).Hom Q.toSubmoduleSystem where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

def submoduleSystem_17 : M.Hom (submoduleSystem_18 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, submoduleIff_59.2 (appInProof_4 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)

def submoduleSystemRelGt : MeasuredSubmoduleSystem.{u} R := .subringLinearMap (submoduleSystem_18 φ) _ (relGt_9 (submoduleSystem_15 φ))

theorem genEqAeval (X : (submoduleSystemRelGt φ).toSubmoduleSystem.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((submoduleSystem_15 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (submoduleIff_59 (φ := φ) (X := (submoduleSystem_15 φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem cauchySeqInProof_2 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem eNNRealInvPos (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (submoduleSystemRelGt φ).IsComplete := by
  refine cauchySeqTendstoConstNhds fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => genEqAeval φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have valuationAlgebraMap_5 : Tendsto (fun n => (φ.app ι (A n), (submoduleSystem_15 φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have hXc : CauchySeq fun n => (submoduleSystem_15 φ).app ι (X n) :=
    (cauchySeqIffRel (M := Q)).2 ((cauchySeqIffRel (M := submoduleSystemRelGt φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (cauchySeqInProof_2 hXc valuationAlgebraMap_5)
  exact ⟨⟨Y.1, (submoduleIff_59 (X := Y)).2 ⟨A, hY⟩⟩,
    (filterIff (M := submoduleSystemRelGt φ)).2 ((filterIff (M := Q)).1 (hY.congr_uniformity valuationAlgebraMap_5))⟩
end Closure

def wittVector_3 (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.Hom (ultra 𝒰 fun _ => M).toSubmoduleSystem :=
  Hom.productSubmodules_2 fun _ => Hom.idImpl M.toSubmoduleSystem

private theorem wittVectorIdentity_162 (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) (A : M.toSubmoduleSystem.Sub ι) :
    (wittVector_3 𝒰 M).app ι A = productSubmodulesSub fun _ => A :=
  Hom.productSubmodulesEqApp _ A

theorem ultraEqRel (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub ι) :
    (ultra 𝒰 fun _ => M).rel ((wittVector_3 𝒰 M).app ι A) ((wittVector_3 𝒰 M).app ι B) = M.rel A B := by
  change tendstoGtRel_15 𝒰 (fun _ => M) _ _ = _
  rw [wittVectorIdentity_162, wittVectorIdentity_162, tendstoGtIdentity_2, tendstoGtEqC]

theorem tendstoInProof_9 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSubmoduleSystem.{u} R}
    {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultra 𝒰 fun _ => M).toSubmoduleSystem.Sub ι) (fun n => (wittVector_3 𝒰 M).app ι (A n)) atTop
      (𝓝 (productSubmodulesSub A)) := by
  refine (filterIff (M := ultra 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := cauchySeqIffRel.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have logHeightLeFinrank : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change tendstoGtRel_15 𝒰 (fun _ => M) _ _ + tendstoGtRel_15 𝒰 (fun _ => M) _ _ ≤ ε
  rw [wittVectorIdentity_162, tendstoGtIdentity_2, tendstoGtIdentity_2, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendstoTendstoGt 𝒰 _) (logHeightLeFinrank.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendstoTendstoGt 𝒰 _) (logHeightLeFinrank.mono fun i hi => hk i hi n hn))

theorem algebraicIndependentLeCard (M : MeasuredSubmoduleSystem.{u} R) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (submoduleSystemRelGt (wittVector_3 𝒰 M)).IsComplete := by
    refine eNNRealInvPos _ fun ι _ A hA => ⟨_, tendstoInProof_9 h𝒰 ?_⟩
    rw [cauchySeqIffRel] at hA ⊢
    simpa only [ultraEqRel] using hA
  obtain ⟨N, ψ, hs, hr⟩ := surjectiveEqRel _ hc
  refine ⟨N, ψ.comp (submoduleSystem_17 (wittVector_3 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := genEqAeval (wittVector_3 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [edistEqRel] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (ultraEqRel 𝒰 M A B)

end ArithmeticProofFramework.RelAddEdistTheory
