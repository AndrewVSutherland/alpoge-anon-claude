module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.IdemMemInterIff
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]
namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def zMemRange (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def grImpl (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.zMemRange f Z n
def finrankIdentityLowRange (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ analyticAtIdentity Z, F.p {k | h k = m} w ∈ analyticAtIdentity Z
variable {F}
theorem InlCondition.polynomialIdentity_2 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]; congr 1; ext; simp
theorem InlCondition.stepIdentity_8 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem InlCondition.subInProof_27 {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (Z : M.Sub Unit) :
    c.subInProof_27 Unit Z = F.grImpl f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [uIdentity, zMemRange, e, hc.polynomialIdentity_2, hc.stepIdentity_8]
theorem InlCondition.eq {c c' : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (hc' : F.InlCondition c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨L2Filtration.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    L2Filtration.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem monotoneSub (f : I → ℤ) : Monotone (F.grImpl f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem subSubBoundEq (f : I → ℤ) (Z : M.Sub Unit) : val (F.grImpl f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.existsSupportMonomialInlCondition f
  rw [← hc.subInProof_27]; exact c.topIntMatrixEq Unit Z
theorem subBoundSubLe (f : I → ℤ) (Y Z : M.Sub Unit) : RealValuedLattice.rankDistance (F.grImpl f Y) (F.grImpl f Z) ≤ RealValuedLattice.rankDistance Y Z :=
  RealValuedLattice.subBound_4 (F.monotoneSub f) (F.subSubBoundEq f) Y Z
theorem stepLeMul {c c' : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c f) (hc' : F.InlCondition c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    RealValuedLattice.rankDistance (X.subInProof_12 γ c) (X.subInProof_12 γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← interIdentity_2, ← interIdentity_2]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := SaturatedFamily.stepLeMul hγ X c c' (F.isComplInProof Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, interIdentityUnionIdentity, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem mulBoundInProof_238 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    RealValuedLattice.rankDistance (F.grImpl f Z) (F.grImpl g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.existsSupportMonomialInlCondition f; obtain ⟨c', hc'⟩ := F.existsSupportMonomialInlCondition g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.stepLeMul hc hc' hB (SaturatedFamily.const Z) h1
  rwa [SaturatedFamily.constIdentity_5 h1, SaturatedFamily.constIdentity_5 h1, hc.subInProof_27, hc'.subInProof_27] at this
variable {F}
theorem matrixLogMemV_2 {n : ℤ} {y : M.W} :
    y ∈ analyticAtIdentity (F.zMemRange f Z n) ↔ ∃ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, hvImpl, rfl⟩ := addIff_6.1 (iffIffAddIff.1 hy).1
    refine ⟨u, (iffIffAddIff.1 hu).1, (iffIffAddIff.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← valueEqZero_53 hvImpl (B := {k | f k = n}) (by tiles), ← map_add,
      stepIffInterIdentityEq (iffIffAddIff.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.stepIff.1 (iffIffAddIff.1 hu).2,
      F.stepIff.1 (hALe (stepIffWIdentityLe (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) hvImpl)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine iffIffAddIff.2 ⟨addIff_6.2 ⟨z, iffIffAddIff.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (stepIffInterIdentityMem hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      stepIffInterIdentityMem hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.stepIff.1 hz']
    rw [← F.addIdentity_164 _ {k | f k = n}, add_neg_cancel_right,
      stepIffInterIdentityEq hz' (B' := {k | f k = n}) (by tiles)]
theorem iffInjIsLocalHom {n : ℤ} {z : M.W} (hz : z ∈ analyticAtIdentity Z) (hz' : z ∈ analyticAtIdentity (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ analyticAtIdentity (F.grImpl f Z) :=
  hALe (le_iSup (F.zMemRange f Z) n) (matrixLogMemV_2.2 ⟨z, hz, hz', rfl⟩)
theorem supIdentity_15 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.grImpl f Z = s.sup (F.zMemRange f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.zMemRange f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine uLeV fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := matrixLogMemV_2.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), emptyEqZero_3]; exact zero_mem _
theorem tBound_8 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    analyticAtIdentity (F.grImpl f Z) ≤ T := by
  rw [supIdentity_15 (s := Finset.univ.image f) (by simp)]
  exact supLeT fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := matrixLogMemV_2.1 hy; exact H n z hz hz'
theorem tBound_4 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ analyticAtIdentity Z, z ∈ analyticAtIdentity (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ analyticAtIdentity T) : F.grImpl f Z ≤ T :=
  uLeV fun _ hw => tBound_8 H hw
theorem tBound_13 {T : M.Sub Unit} (hZImpl : F.finrankIdentityLowRange h Z) (H : ∀ k₀, ∀ z ∈ analyticAtIdentity Z,
    z ∈ analyticAtIdentity (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ analyticAtIdentity T) : F.grImpl f Z ≤ T := by
  refine tBound_4 fun n z hz hz' => ?_
  rw [← F.univIdentity_11 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.interIdentity]
    exact H k₀ _ (hZImpl _ z hz) (stepIffInterIdentityMem hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      emptyEqZero_3]; exact zero_mem _
theorem tBoundComap (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.finrankIdentityLowRange f (F.grImpl (-f) Z) :=
    fun m _ hw =>
  tBound_8 (T := (analyticAtIdentity (F.grImpl (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.interIdentity]
    by_cases e : m = -n
    · rw [stepIffInterIdentityEq hz' (B' := {k | (-f) k = n}) (by tiles)]; exact iffInjIsLocalHom hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), emptyEqZero_3]
      exact zero_mem _) hw
theorem tBoundSubEq (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (A : Set I) : F.grImpl f (F.E A) = F.E A :=
  RealValuedLattice.aEqB_3 (tBound_4 fun _ _ hz _ => stepIffInterIdentityMem hz fun _ hk _ => hk) (F.subSubBoundEq f _).ge
theorem leAntisymmLeInfLe (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.grImpl f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.subSubBoundEq f (Z ⊓ _)]
  refine congrArg val (le_antisymm (uLeV fun w hw => ?_)
    (le_inf (F.monotoneSub f inf_le_left) ((F.monotoneSub f inf_le_right).trans (F.tBoundSubEq f _).le)))
  have := tBound_8 (T := (analyticAtIdentity (F.grImpl f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (iffIffAddIff.1 hw).1
  · rwa [Submodule.mem_comap, F.stepIff.1 (iffIffAddIff.1 hw).2] at this
  rw [Submodule.mem_comap, F.interIdentity]
  by_cases hl : n ≤ l
  · rw [stepIffInterIdentityEq hz' (B' := {k | f k = l}) (by tiles)]
    exact iffInjIsLocalHom (iffIffAddIff.2 ⟨hz, hALe (stepIffWIdentityLe fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [valueEqZero_53 hz' (by tiles)]; exact zero_mem _
theorem tBoundHzEq (hZImpl : F.finrankIdentityLowRange h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.grImpl f Z = F.grImpl g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.grImpl f Z ≤ F.grImpl g Z :=
    fun {f g} H => tBound_13 hZImpl fun k₀ z hz hz' => by
      rw [stepIffInterIdentityEq hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact iffInjIsLocalHom hz (hALe (stepIffWIdentityLe fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem tBoundHzEq_2 (hY : F.finrankIdentityLowRange h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.grImpl g (F.grImpl f Y) = F.grImpl g Y := by
  refine (RealValuedLattice.aEqB_3 (tBound_13 hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [subSubBoundEq, subSubBoundEq, subSubBoundEq]))).symm
  have hw := iffInjIsLocalHom (f := f) hz
    (hALe (stepIffWIdentityLe fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := iffInjIsLocalHom (f := g) hw (stepIffInterIdentityMem hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.interIdentity, stepIffInterIdentityEq hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem mulBoundInProof_95 (hY : F.finrankIdentityLowRange h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    RealValuedLattice.rankDistance (F.grImpl g (F.grImpl f Y)) (F.grImpl g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have isOpenMemTarget : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← tBoundHzEq_2 (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.subBoundSubLe g _ _).trans (F.mulBoundInProof_238 isOpenMemTarget Y)
end SubalgebraEndIdemSupportIdentityData_3
def subCard (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem maxLeLog (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    subCard x s Z ≤ s.card * M.mass :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => CompleteRankLattice.leTopOrdNonnegLe (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem subCardLeCard (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    subCard x s Y - subCard x s Z ≤ s.card * RealValuedLattice.rankDistance Y Z := by
  rw [subCard, subCard, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((RealValuedLattice.subBound _ _).trans (RealValuedLattice.relIdentityAddLeAddLe Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem leInfMonotoneSubLe (A : Set I) : F.grImpl g (Z ⊓ F.E A) ≤ F.grImpl g Z ⊓ F.E A :=
  le_inf (F.monotoneSub g inf_le_left) ((F.monotoneSub g inf_le_right).trans (F.tBoundSubEq g A).le)
theorem subCardBound (A : ℤ → Set I) :
    subCard (fun n => F.E (A n)) s Z ≤ subCard (fun n => F.E (A n)) s (F.grImpl g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.subSubBoundEq g _).symm.le.trans (RealValuedLattice.strictMonotoneLe (F.leInfMonotoneSubLe g Z (A n)))
theorem subCardIdentity :
    subCard (fun n => F.E {k | n ≤ f k}) s (F.grImpl f Z) = subCard (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.leAntisymmLeInfLe f Z n
theorem isComplComplOfPredLe (n : ℤ) :
    (F.grImpl g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.grImpl g (F.zMemRange f Z n) := by
  refine uLeV fun w hw => ?_
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := addIff_6.1 (iffIffAddIff.1 hw).1
  rw [← F.stepIff.1 (iffIffAddIff.1 hw).2, map_add, valueEqZero_53 hvImpl (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (tBound_8 (T := (analyticAtIdentity (F.grImpl g (F.zMemRange f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.interIdentity, Set.inter_comm, ← F.interIdentity]
  exact iffInjIsLocalHom (matrixLogMemV_2.2 ⟨z, (iffIffAddIff.1 hz).1, (iffIffAddIff.1 hz).2,
    (stepIffInterIdentityEq (iffIffAddIff.1 hz).2 (by tiles)).symm⟩) (stepIffInterIdentityMem hz' fun _ hk _ => hk)
theorem subCardBound_3 (hs : ∀ k, f k ∈ s) : RealValuedLattice.rankDistance (F.grImpl f (F.grImpl g Z)) (F.grImpl g (F.grImpl f Z)) ≤
    2 * (subCard (fun n => F.E {k | n ≤ f k}) s (F.grImpl g Z) -
      subCard (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, RealValuedLattice.rel (t.sup (F.zMemRange f (F.grImpl g Z))) (F.grImpl g (F.grImpl f Z)) ≤
      ∑ n ∈ t, (val (F.grImpl g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (RealValuedLattice.relEqZero bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (RealValuedLattice.relBound_13 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.isComplComplOfPredLe f g Z n).trans (F.monotoneSub g (le_iSup (F.zMemRange f Z) n))
    refine (RealValuedLattice.relBound _ hX).trans ((RealValuedLattice.relBound_7 _ _ _).trans
      ((RealValuedLattice.relLeENNReal _ _ _).trans_eq ?_))
    rw [RealValuedLattice.rel, inf_eq_right.2 (F.leInfMonotoneSubLe g Z _), F.subSubBoundEq]
  have h1 := sub s
  rw [← supIdentity_15 (F := F) (Z := F.grImpl g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := RealValuedLattice.subEqRel (F.grImpl f (F.grImpl g Z)) (F.grImpl g (F.grImpl f Z))
  simp only [subSubBoundEq, sub_self] at h2
  simp only [subCard, RealValuedLattice.relIdentity_2]
  linarith
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
