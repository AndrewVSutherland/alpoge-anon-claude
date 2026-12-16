module

public import P.PrimeDigitModels.StableGLModPrimePower.FinrankIdentityLowRange

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixConditionMembership cardEqFintypeCardCardSubtype spanIdentity_4 zModIsUnit)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (FixCondition)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition (spanIdentity_39)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : stableGLModPow p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem evalIdentity_11 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : MixedSampleSpace) :
    linearForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coordVar q (ι l) ω) a := rfl

theorem linearIndependentGtFinsupp {R : Type} [CommRing R] (g : stableGL R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem isUnitEqFinsupp {R : Type} [CommRing R] [Nontrivial R] {g g' : stableGL R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have hvImpl : LinearIndependent R v := linearIndependentGtFinsupp g s
  have hv' : LinearIndependent R v' := linearIndependentGtFinsupp g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span hvImpl
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem submoduleIdentity_89 (hg : stableGL.ActsBelow g d) : Submodule.span (ZMod (p ^ (j + 1))) (column g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (column (1 : stableGLModPow p j) '' Finset.range d) := by
  have himage : ∀ g' : stableGLModPow p j, column g' '' ↑(Finset.range d) =
      (g' : VectorModPow p j ≃ₗ[ZMod (p ^ (j + 1))] VectorModPow p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : VectorModPow p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : VectorModPow p j ≃ₗ[ZMod (p ^ (j + 1))] VectorModPow p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : VectorModPow p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v hvImpl => le ⟨v, hvImpl, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : VectorModPow p j ≃ₗ[ZMod (p ^ (j + 1))] VectorModPow p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : stableGLModPow p j) : VectorModPow p j ≃ₗ[ZMod (p ^ (j + 1))] VectorModPow p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v hvImpl => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, hvImpl⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem evalIdentityLinearMapGt {a : VectorModPow p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (column g '' s)) :
    IsDeterminedBy (linearForm _ ι a) fun ω (l : s) => vEqZero ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [evalIdentity_11]
  | add a b _ _ ha hb => simp only [evalIdentity_11, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [evalIdentity_11, map_smul] at ha ⊢; rw [ha]

theorem zModGt_6 {R : Type} [CommRing R] [Fintype R] {E : σ → MixedSampleSpace → R} (hE : IsUniformLocal fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : IsUniformLocal fun ω α => natDegreeNeEval (M α) E ω := by
  have := hM.invertible
  have hfunImpl : (fun ω α => natDegreeNeEval (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [natDegreeNeEval, Matrix.mulVec, dotProduct]
  rw [hfunImpl]
  exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE _

theorem coordGt_2 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → MixedSampleSpace → R}
    (hE : IsUniformLocal fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : IsUniformLocal (pairVariables (E a) (E b)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure SmoothSmoothBijContDiffOnData (x : PrimePowerFiltrationRule W (j + 1)) (m : ℝ) : Prop where
  eqvRefl : IsCenteredEquivariant x
  flat : Le x x
  succHG : Le x (entropyFiltration W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, IsUniformLocal E → x (fun ω => β * E ω) = x E
  mass : ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : PrimePowerFiltrationRule W (j + 1)) (g : stableGLModPow p j)
    (s : Finset ℕ) : W.M.F := boxSum s fun l => x (vEqZero ι g l)

variable {x y : PrimePowerFiltrationRule W (j + 1)} {m : ℝ}

theorem matrixZModEqMul_2 (hx : Eqv x) (g' : stableGLModPow p j) : stableGLToRenaming _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold RenamingSupportSingleSubsetTheory.V
  rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
  refine spanIdentity fun l _ => ?_
  rw [hx _ _ (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι g l), ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.locEqMul]

theorem rangeImageRange (hx : Eqv x) (hg : stableGL.ActsBelow g d) : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold RenamingSupportSingleSubsetTheory.V
  rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
  refine spanIdentity fun l hl => ?_
  rw [hx _ _ (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι g l)]
  congr 1
  exact ArithmeticProofFramework.ResidueGeometry.Renaming.zIdentity_2 hσ hdisj.symm
    (ArithmeticProofFramework.ResidueGeometry.dependsOnRangeImage ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem leSucc {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) :
    SmoothSmoothBijContDiffOnData (G.up (j + 1)) (j * windowMass η) :=
  let ⟨eqvRefl, flat, rBound_10, unit, mass, _⟩ := ArithmeticProofFramework.ResidueGeometry.IsGoodRule.matrixGtIndicatorBase h hG (Nat.le_succ j)
  ⟨eqvRefl, flat, rBound_10, unit, mass⟩

theorem isFiniteMeasureGtIndicatorIdentity (hx : IsCenteredEquivariant x) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y :=
  matrixConditionMembership (iffCardSubmoduleIndep.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.isCentered _ ((iffCardSubmoduleIndep.1 hE).1 α), Eqv.aevalEqU hx.eqv ((iffCardSubmoduleIndep.1 hE).1 α)⟩

private theorem updateGt_8 {Γ : Type} [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    IsUniformLocal fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniqueApplySymmApply (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem sumIdentity_387 {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    linearForm q ι (∑ β, c β • a β) = natDegreeNeEval c fun β => linearForm q ι (a β) := by
  funext ω
  simp only [evalIdentity_11, map_sum, map_smul, natDegreeNeEval, smul_eq_mul]

private theorem updateRowEqUpdate_2 {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → MixedSampleSpace → R)
    (a : σ) (r : σ → R) :
    (fun α => natDegreeNeEval (M.updateRow a r α) E) = Function.update (fun α => natDegreeNeEval (M α) E) a (natDegreeNeEval r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem isLocalRingZMod (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have hvalImpl : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact hvalImpl (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem boxIdentity_9 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    {j : ℕ} {x : PrimePowerFiltrationRule W (j + 1)} {m : ℝ} (hx : RenamingSupportSingleSubsetTheory.SmoothSmoothBijContDiffOnData x m) {A B : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hAB : IsUniformLocal (pairVariables A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    RadialMetricAction.box (x fun ω => A ω + u * B ω) (x B) = RadialMetricAction.box (x A) (x B) := by
  have hB : IsUniformLocal B := (ArithmeticProofFramework.ResidueGeometry.indepIff.1 hAB).2.1
  have hZModIdentity_44 : IsUniformLocal (pairVariables A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (uniqueApplySymmApply ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) hZModIdentity_44
  rwa [hx.unit u B hB] at key

private theorem boxIdentity_10 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    {j : ℕ} {x : PrimePowerFiltrationRule W (j + 1)} {m : ℝ} (hx : RenamingSupportSingleSubsetTheory.SmoothSmoothBijContDiffOnData x m) {A B : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hAB : IsUniformLocal (pairVariables A B)) (c : ZMod (p ^ (j + 1))) :
    RadialMetricAction.box (x fun ω => A ω + c * B ω) (x B) = RadialMetricAction.box (x A) (x B) := by
  have := isLocalRingZMod p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact boxIdentity_9 hx hAB u
  · have hAB' : IsUniformLocal (pairVariables (fun ω => A ω + B ω) B) := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.updateGt hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have honeImpl : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, boxIdentity_9 hx hAB' (-u), honeImpl, boxIdentity_9 hx hAB 1]

theorem spanIdentity_76 (hx : SmoothSmoothBijContDiffOnData x m) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (boxSum Finset.univ fun α => x (natDegreeNeEval (M α) E)) = boxSum Finset.univ fun α => x (E α) := by
  have hADistinct_3 : ∀ F : σ → MixedSampleSpace → ZMod (p ^ (j + 1)), (IsUniformLocal fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (boxSum Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ boxSum ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := isFiniteMeasureGtIndicatorIdentity hx.eqvRefl hF
      SupportSingleSubsetIsDenseTheory.FixCondition.spanIdentity_39 ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (IsUniformLocal fun ω α => natDegreeNeEval (N α) E ω) ∧
      (boxSum Finset.univ fun α => x (natDegreeNeEval (N α) E)) = boxSum Finset.univ fun α => x (E α)
  have atTopAlgebraMap : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have mulLeAdd : ∀ α, natDegreeNeEval ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => natDegreeNeEval (N α) E) l (fun ω => β * natDegreeNeEval (N l) E ω) α := by
        intro α; rw [congrFun (updateRowEqUpdate_2 N E l _) α]; congr 1
        funext ω; simp [natDegreeNeEval, Finset.mul_sum, mul_assoc]
      simp only [P, mulLeAdd]
      refine ⟨updateGt_8 hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (spanIdentity fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((iffCardSubmoduleIndep.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => natDegreeNeEval (N α) E
      have mulLeAdd : ∀ α, natDegreeNeEval ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (updateRowEqUpdate_2 N E l _) α]; congr 1
        funext ω; simp [F, natDegreeNeEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : IsUniformLocal fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        updateGt_8 hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, mulLeAdd]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [hADistinct_3 _ hU l l' hll,
        hADistinct_3 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        boxIdentity_10 hx (coordGt_2 hN.1 hll) c]
      congr 1
      refine spanIdentity fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have honeImpl : ∀ α, natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [natDegreeNeEval, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [honeImpl] using hE, by simp only [honeImpl]⟩
  exact (zModIsUnit (n := j) ∅ P hP1 atTopAlgebraMap.1
      (fun N l l' h _ hN => by simpa using atTopAlgebraMap.2 N l l' 1 h hN)
    (fun N l l' h hN => atTopAlgebraMap.2 N l l' _ h hN) M hM (by simp)).2

theorem matrixConditionMembership_3 (hx : IsCenteredEquivariant x) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ l ∈ s, x (vEqZero ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y := by
  have hU := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.embeddingSubtypeGt ι g s
  obtain ⟨K, hK, hmem, hN⟩ := ArithmeticProofFramework.ResidueGeometry.matrixConditionMembership (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep.1 hU).2
    (x := fun l : s => x (RenamingSupportSingleSubsetTheory.vEqZero ι g l)) fun l =>
      ⟨hx.isCentered _ (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι g l),
        ArithmeticProofFramework.ResidueGeometry.Eqv.aevalEqU hx.eqv (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem rowFlatEq (hx : SmoothSmoothBijContDiffOnData x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (column g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, mulLeAdd⟩ := isUnitEqFinsupp e
  have coe : ∀ (K : Set W.M.F), SmulBoxMatrixInfixlData K → ∀ (g : stableGLModPow p j) (t : Finset ℕ),
      (∀ l ∈ t, x (vEqZero ι g l) ∈ K) →
      (boxSum t fun l => x (vEqZero ι g l)) = boxSum Finset.univ fun l : t => x (vEqZero ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.spanIdentity_7 _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership_3 hx.eqvRefl ι g s
  obtain ⟨K', hK', hmemImpl, -⟩ := matrixConditionMembership_3 hx.eqvRefl ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' hmemImpl]
  have hmapImpl : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← hmapImpl, hK'.spanIdentity_7 i.toEmbedding (u := fun l : s' => x (vEqZero ι g' l)) fun l _ =>
      hmemImpl _ (i l).2]
  have hE : ∀ α : s, vEqZero ι g' ↑(i α) = natDegreeNeEval (M α) fun β : s => vEqZero ι g ↑β := by
    intro α
    show linearForm _ ι ((g' : VectorModPow p j ≃ₗ[ZMod (p ^ (j + 1))] VectorModPow p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [mulLeAdd α, sumIdentity_387]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (spanIdentity_76 hx (embeddingSubtypeGt ι g s) hM).symm

theorem rangeIdentity_22 (hx : SmoothSmoothBijContDiffOnData x m) (hg : stableGL.ActsBelow g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.rowFlatEq hx (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.submoduleIdentity_89 hg).symm

theorem matrixCondition_16 (hx : IsCenteredEquivariant x) : IsPolarToInvariants (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.matrixConditionMembership_3 hx ι g s
  hN _ (ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.spanInProof ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem spanMem (hx : Eqv x) : V ι x g s ∈ finrankIdentityLowRange W ι g := by
  exact SmulBoxSpanDisjointUnionRightData.spanInProof evalIffSmul_3 fun l _ => zMembership_6 (Eqv.aevalEqU hx (memSingletonSelfSubgroupZMod ι g l))

theorem matrixIdentity_223 (hx : IsCenteredEquivariant x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : IsFixedByStabilizer (vEqZero ι g i) u) :
    conePairing (V ι x g s) u = conePairing (x (vEqZero ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := matrixConditionMembership_3 hx ι g s
  set f : ℕ → W.M.F := fun l => x (vEqZero ι g l)
  set Z := fun ω (l : s.erase i) => vEqZero ι g l ω
  have hfix : ∀ l, IsFixedByStabilizer (vEqZero ι g l) (f l) := fun l => Eqv.aevalEqU hx.eqv (memSingletonSelfSubgroupZMod ι g l)
  have hIndepEqMono_3 : IsDeterminedBy (vEqZero ι g i) fun ω (l : ({i} : Finset ℕ)) => vEqZero ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have hrestImpl : IsPolarToInvariants (boxSum (s.erase i) f) :=
    hN _ (SmulBoxSpanDisjointUnionRightData.spanInProof ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (distIdentity_2 (Z := Z) (indepGt_10 ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    hrestImpl (fun _ _ => (matrixEqZero_2 _).le) (by rwa [RadialMetricAction.boxEqTop])
    (SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed Z).1 fun l hl => IsFixedByStabilizer.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (submoduleMatrixIsClosed Z).1.zero (IsFixedByStabilizer.mono (hfix i) hIndepEqMono_3) (IsFixedByStabilizer.mono hu hIndepEqMono_3)).2.1
  have hV : V ι x g s = f i ⊞₂ boxSum (s.erase i) f := by
    change boxSum s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact spanIdentity_4 hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, RadialMetricAction.boxMidIdentityEq]
  simpa [RadialMetricAction.xIdentity, RadialMetricAction.matrixEqZero] using key

theorem matrixEqSum_2 (hx : SmoothSmoothBijContDiffOnData x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    conePairing (V ι x g s) (AddSubmonoidIsFormCondition W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.sumGt ι g β).lowIdentity _ (spanMem hx.eqvRefl.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι g l
  rw [ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is.top (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.coordSubgroupZMod ι g l),
    ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.matrixIdentity_223 hx.eqvRefl (hβ hl) (ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 hu.1),
        RadialMetricAction.matrixIdentity, hx.mass _ hu]

theorem finsuppIdentity_46 : AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (entropyFiltration W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold AddSubmonoidIsFormCondition V; rw [hs]
  refine spanIdentity fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := finsuppIdentity_15 (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, finsuppEqSubMembership] at h2
  rw [h1, h2]

theorem spanIdentity_45 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) {A B : ℕ → MixedSampleSpace → ZMod (p ^ (j + 1))}
    (h : IsUniformLocal (pairVariables (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (boxSum s fun l => x (A l)) ⊞₂ (boxSum s fun l => y (B l)) = boxSum s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → MixedSampleSpace → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have hZImpl : IsUniformLocal fun ω i => Z i ω := by
    have := h.comp (uniqueApplySymmApply (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨hZ1, hAlgebraicIndependentGt⟩ := iffCardSubmoduleIndep.1 hZImpl
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hAlgebraicIndependentGt (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.isCentered _ (hZ1 (.inl l)), Eqv.aevalEqU hx.eqv (hZ1 (.inl l))⟩
    | inr l => exact ⟨hy.isCentered _ (hZ1 (.inr l)), Eqv.aevalEqU hy.eqv (hZ1 (.inr l))⟩
  exact (hK.spanIdentity_5 (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem rangeIdentity_37 (hx : SmoothSmoothBijContDiffOnData x m) {τ : mixedRenamingGroup} (hτ : RenamingBothCondition (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V evenEmbedding x 1 (Finset.range d) ⊞₂ entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) =
      V submoduleSubfieldZMod_4 x 1 (Finset.range d) ⊞₂ entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : stableGL.ActsBelow (1 : stableGLModPow p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have hSubgroupZModEqCoord : ∀ (ι : ℕ ↪ ℕ) l, vEqZero ι (1 : stableGLModPow p j) l = coordVar (p ^ (j + 1)) (ι l) := fun ι l =>
      finsuppEqCoord ι l
  have hF : entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) = V evenEmbedding (entropyFiltration W : PrimePowerFiltrationRule W (j + 1)) (1 : stableGLModPow p j)
      (Finset.range d) := by
    rw [← finsuppIdentity_46, (rangeEqSubmoduleSize one).1]
  have hSubmoduleHAIdentity := submoduleHA (coordGt_4 (logHeightLeLog p j) (Finset.range d))
  have hUpdateGtIdentity := updateGt hSubmoduleHAIdentity
  rw [hF]
  unfold V
  rw [spanIdentity_2, spanIdentity fun l hl => by
    rw [hx.eqvRefl.eqv τ _ (memSingletonSelfSubgroupZMod evenEmbedding 1 l), hSubgroupZModEqCoord, (hτ.2 l hl).1,
      show (fun ω => coordVar (p ^ (j + 1)) (evenEmbedding l) ω + coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ω) =
        fun ω => coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ω + coordVar (p ^ (j + 1)) (evenEmbedding l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [hSubgroupZModEqCoord]
  rw [spanIdentity_45 hx.eqvRefl submoduleInProof_64 (A := fun l ω => coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ω + coordVar
      (p ^ (j + 1)) (evenEmbedding l) ω)
      (B := fun l => coordVar (p ^ (j + 1)) (evenEmbedding l)) hUpdateGtIdentity,
    spanIdentity_45 hx.eqvRefl submoduleInProof_64 (A := fun l => coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 l))
        (B := fun l => coordVar (p ^ (j + 1)) (evenEmbedding l)) hSubmoduleHAIdentity]
  refine spanIdentity fun l hl => hx.succHG _ _ ?_
  exact hSubmoduleHAIdentity.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
