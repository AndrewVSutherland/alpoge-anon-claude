module

public import P.ResidueGeometry.GroupActionModules.Congr

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev supportEqAlgebraMap (p m : ℕ) (r : ℕ → ℕ) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := Finsupp.lmapDomain _ _ r

theorem finsuppMapDomainSingleEq (r : ℕ → ℕ) (l : ℕ) : supportEqAlgebraMap p m r (basisVec l) = basisVec (r l) :=
  Finsupp.mapDomain_single

theorem finsuppLmapDomainCompEq (r r' : ℕ → ℕ) : supportEqAlgebraMap p m r ∘ₗ supportEqAlgebraMap p m r' = supportEqAlgebraMap p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem linearMapIdentity_6 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    supportEqAlgebraMap p m r ∘ₗ supportEqAlgebraMap p m r' = LinearMap.id := by
  rw [finsuppLmapDomainCompEq, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem submoduleMapMonoLe {B : subringInProof_5 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ subringInProof_85 p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (supportEqAlgebraMap p m r) ≤ subringInProof_85 p m T :=
  (Submodule.map_mono hB).trans (subringLeN fun l hl => by rw [finsuppMapDomainSingleEq]; exact submoduleSubfieldMemSubring (h l hl))

theorem bLeUniv (B : subringInProof_5 p m) : B ≤ subringInProof_85 p m Set.univ :=
  fun _ _ => valueEqZero_135.2 fun _ h => (h trivial).elim

theorem interIff {S T : Set ℕ} {v : VectorModPow p m} :
    v ∈ subringInProof_85 p m (S ∩ T) ↔ v ∈ subringInProof_85 p m S ∧ v ∈ subringInProof_85 p m T := by
  rw [subringInProof_85, Finsupp.supported_inter, Submodule.mem_inf]

private theorem bLeSubring_2 {B : subringInProof_5 p m} {S T U : Set ℕ} (hS : B ≤ subringInProof_85 p m S) (hT : B ≤ subringInProof_85 p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ subringInProof_85 p m U :=
  fun _ hvImpl => subringBound_6 (fun l hl => h l hl.1 hl.2) (interIff.2 ⟨hS hvImpl, hT hvImpl⟩)

def SubalgebraEndIdemSupportIdentityData (f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVec l) ∈ subringInProof_85 p m {l' | w' l' = w l}

theorem submoduleInProof_259 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : SubalgebraEndIdemSupportIdentityData (supportEqAlgebraMap p m r) w w' :=
  fun l => by rw [finsuppMapDomainSingleEq]; exact submoduleSubfieldMemSubring (h l)

theorem SubalgebraEndIdemSupportIdentityData.intermediateFieldGt {f g : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {w w' : ℕ → ℤ} (hf : SubalgebraEndIdemSupportIdentityData f w w')
    (hg : SubalgebraEndIdemSupportIdentityData g w w') : SubalgebraEndIdemSupportIdentityData (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem SubalgebraEndIdemSupportIdentityData.smul {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {w w' : ℕ → ℤ} (hf : SubalgebraEndIdemSupportIdentityData f w w')
    (c : ZMod (p ^ (m + 1))) : SubalgebraEndIdemSupportIdentityData (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

namespace SubfieldActSubgroupZModModulesData
variable (X) in
def submoduleInProof_72 (w : ℕ → ℤ) (B : subringInProof_5 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ subringInProof_85 p m {l | k l = w l} → X.SubringCondition_6 k B

namespace submoduleInProof_72
variable {w w' : ℕ → ℤ} {B B' : subringInProof_5 p m} {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}

theorem subringLinearMap {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ subringInProof_85 p m {l | k l = w l}) (h : X.SubringCondition_6 k B) :
    X.submoduleInProof_72 w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    bLeSubring_2 e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem bLeSubring_4 (k : ℕ →₀ ℤ) (B : subringInProof_5 p m) : B ≤ subringInProof_85 p m {l | k l = k l} :=
  (bLeUniv B).trans (subringBound_6 fun _ _ => rfl)

theorem submoduleInProof_207 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.SubringCondition_6 k B) : X.submoduleInProof_72 k B := subringLinearMap hB (bLeSubring_4 k B) h

theorem subringCondition {k : ℕ →₀ ℤ} (h : X.submoduleInProof_72 k B) : X.SubringCondition_6 k B := h.2 k (bLeSubring_4 k B)

theorem congr (h : X.submoduleInProof_72 w B) (e : B ≤ subringInProof_85 p m {l | w l = w' l}) : X.submoduleInProof_72 w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    bLeSubring_2 e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem evalDistinct_2 (hB : B.FG) {c : ℤ} (e : B ≤ subringInProof_85 p m {l | w l = c}) : X.submoduleInProof_72 w B :=
  ⟨hB, fun k e' => SubringCondition_6.subringCondition_2 (.inl hB) <| leAntisymmLeISupOfLe (c := c) <|
    bLeSubring_2 (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem numberFieldEqOne : X.submoduleInProof_72 w ⊥ := evalDistinct_2 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.submoduleInProof_72 w B) (h' : X.submoduleInProof_72 w' B) : X.submoduleInProof_72 (w + w') B := by
  refine ⟨h.1, fun k algebraMapIdentity_6 => ?_⟩
  obtain ⟨s, hs⟩ := bLeSubring h.1
  obtain ⟨k₁, hk₁⟩ := addEqSym s w
  have h₂ := h'.2 (k - k₁) <| bLeSubring_2 hs algebraMapIdentity_6 fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (subringBound_6 hk₁))).add h₂

theorem aevalEqRange (h : X.submoduleInProof_72 w B) (T : Set ℕ) : X.submoduleInProof_72 w (B ⊓ subringInProof_85 p m T) := by
  classical
  refine ⟨neZeroPowNeZero_2 h.1 inf_le_left, fun k algebraMapIdentity_6 => ?_⟩
  obtain ⟨s, hs⟩ := bLeSubring h.1
  obtain ⟨k₁, hk₁⟩ := addEqSym s w
  have hc := (h.2 k₁ (hs.trans (subringBound_6 hk₁))).aevalEqRange h.1 (s.filter (· ∉ T))
  have e : B ⊓ subringInProof_85 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ subringInProof_85 p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, valueEqZero_135]
    refine fun hvImpl => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact valueEqZero_135.1 (hs hvImpl) l hls
  rw [e] at hc
  exact hc.congr (neZeroPowNeZero_2 h.1 inf_le_left) <| bLeSubring_2 (inf_le_left.trans hs) algebraMapIdentity_6
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem submoduleInProof_426 (h : X.submoduleInProof_72 w B) {s t : Finset ℕ} (hs : B ≤ subringInProof_85 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m (t ∩ {l' | w' l' = w l})) : X.submoduleInProof_72 w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := addEqSym (s ∪ t) fun l => if l ∈ s then w l else w' l
  have mulIdentity_8 : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have zeroLeCardDistinct : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m t := fun l hl => subringBound_6 Set.inter_subset_left (hf l hl)
  refine subringLinearMap (h.1.map f) ((Submodule.map_mono hs).trans (subringLeN fun l hl =>
    subringBound_6 zeroLeCardDistinct (hft l hl))) (SubringCondition_6.submoduleInProof_272 h.1 hs
    (fun l hl => subringBound_6 (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => subringBound_6 (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (zeroLeCardDistinct x hx.1).trans ((hx.2 : w' x = w l).trans (mulIdentity_8 l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (subringBound_6 mulIdentity_8))))

theorem map (h : X.submoduleInProof_72 w B) (hf : SubalgebraEndIdemSupportIdentityData f w w') : X.submoduleInProof_72 w' (B.map f) := by
  obtain ⟨s, hs⟩ := bLeSubring h.1
  set T := s.biUnion fun l => (f (basisVec l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.submoduleInProof_426 (f := supportEqAlgebraMap p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [finsuppMapDomainSingleEq]
      exact submoduleSubfieldMemSubring ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.submoduleInProof_426 (f := f ∘ₗ supportEqAlgebraMap p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (submoduleMapMonoLe hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx hxTImpl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s hxTImpl); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, finsuppMapDomainSingleEq, Nat.add_sub_cancel]
      exact interIff.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    linearMapIdentity_6 (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem submoduleEqTop (h : X.submoduleInProof_72 w B) (h' : X.submoduleInProof_72 w B') : X.submoduleInProof_72 w (B ⊔ B') := by
  have g₀ := h.map (submoduleInProof_259 (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (submoduleInProof_259 (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (supportEqAlgebraMap p m (2 * ·))) (B'.map (supportEqAlgebraMap p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (submoduleMapMonoLe (bLeUniv B) fun l _ => Set.mem_range_self l)
      (submoduleMapMonoLe (bLeUniv B') fun l _ => Set.mem_range_self l)
  have g : X.submoduleInProof_72 (fun l => w (l / 2)) (B.map (supportEqAlgebraMap p m (2 * ·)) ⊔ B'.map (supportEqAlgebraMap p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k algebraMapIdentity_6 => (g₀.2 k (le_sup_left.trans algebraMapIdentity_6)).submoduleEqTop (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans algebraMapIdentity_6))⟩
  have := g.map (f := supportEqAlgebraMap p m (· / 2)) (w' := w) (submoduleInProof_259 fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    linearMapIdentity_6 (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    linearMapIdentity_6 (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem submoduleInProof_241 (s : Finset ℕ) : X.submoduleInProof_72 w (subringInProof_85 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [subringInProof_85] using (numberFieldEqOne : X.submoduleInProof_72 w ⊥)
  | insert a s _ ih =>
    rw [subringInProof_85, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (evalDistinct_2 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring rfl))).submoduleEqTop ih
end submoduleInProof_72
end SubfieldActSubgroupZModModulesData
end ArithmeticProofFramework.PrimePowerModules
