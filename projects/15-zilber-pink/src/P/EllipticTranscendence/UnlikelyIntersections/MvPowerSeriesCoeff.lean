import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Base
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialAlgebraMap
import P.EllipticTranscendence.UnlikelyIntersections.ToMGerm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SubmoduleDimCondition.submoduleSubmodule_2

open Filter DimFinrankCondition_2 JInvariantUnlikelyIntersections MvPolynomial
open UnlikelyIntersections.Z (hyp subringInProof_2 IooCarrier dualNumber_9)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def intermediateFieldInProof_33 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem intermediateFieldIffIsAlgebraic {S : Set F} {a : F} : a ∈ intermediateFieldInProof_33 C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem intermediateFieldEqAlgebraic_2 (S : Set F) : (intermediateFieldInProof_33 C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => intermediateFieldIffIsAlgebraic.trans (UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentIffIsAlgebraic S a).symm

theorem sSubsetIntermediateField (S : Set F) : S ⊆ intermediateFieldInProof_33 C S := by
  rw [intermediateFieldEqAlgebraic_2]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem intermediateFieldBound_5 {S S' : Set F} (h : S' ⊆ intermediateFieldInProof_33 C S) : intermediateFieldInProof_33 C S' ≤ intermediateFieldInProof_33 C S := by
  intro a ha
  have ha' : a ∈ (intermediateFieldInProof_33 C S' : Set F) := ha
  change a ∈ (intermediateFieldInProof_33 C S : Set F)
  rw [intermediateFieldEqAlgebraic_2] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem aMemIntermediateField_4 {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ intermediateFieldInProof_33 C S) : a ∈ intermediateFieldInProof_33 C S :=
  intermediateFieldIffIsAlgebraic.2 ((intermediateFieldIffIsAlgebraic.1 h).of_pow hr)

theorem fMemK {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (hq0Impl : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq hq0Impl h]
  exact K.div_mem hp hq

theorem cardBound_32 {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ intermediateFieldInProof_33 C (Set.range g)) :
    aevalLeMul C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← intermediateFieldEqAlgebraic_2]
    exact Set.range_subset_iff.2 h
  have h2 : UnlikelyIntersections.setTrdeg C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem cardBound_31 {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ aevalLeMul C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ UnlikelyIntersections.setTrdeg C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : UnlikelyIntersections.setTrdeg C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [aevalLeMul] using ENat.toNat_le_toNat h2 h3

theorem valuePos_108 {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < aevalLeMul C x := by
  have := cardBound_31 x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

theorem keyRangeLe (h4 : MvPowerSeriesMonomialCondition) {C' F' ι κ : Type} [Field C'] [Field F'] [Algebra C' F'] [Fintype ι] [Fintype κ]
    (φ : C →+* C') (x : ι → F) (y : ι → F') (f : κ → ι)
    (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    aevalLeMul C' (fun k => y (f k)) ≤ aevalLeMul C x := by
  obtain ⟨I, hI, hind, -⟩ := h4.2.2.2 C' F' κ fun k => y (f k)
  rw [← hI, ← Fintype.card_coe]
  refine cardBound_31 x (fun i : I => f i) (algebraicIndependent_iff.2 fun G hG => ?_)
  have h1 := h (rename (fun i : I => f i) G) (by rwa [aeval_rename])
  rw [eval₂_rename, ← eval₂_map] at h1
  exact map_injective φ φ.injective ((algebraicIndependent_iff.1 hind _ h1).trans (map_zero _).symm)

theorem ringHomLeIdeal {ι : Type} (d : ι → F)
    (h : ∀ e e', ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![d e, d e'] H = 0) :
    ∃ δ : F, ∀ e, d e ∈ intermediateFieldInProof_33 C {δ} := by
  by_cases h0 : ∀ e, IsAlgebraic C (d e)
  · exact ⟨0, fun e => intermediateFieldIffIsAlgebraic.2 ((h0 e).tower_top _)⟩
  push Not at h0
  obtain ⟨e0, he0⟩ := h0
  refine ⟨d e0, fun e => ?_⟩
  by_contra he
  obtain ⟨H, hH, hz⟩ := h e e0
  have h1 : AlgebraicIndependent C fun _ : Fin 1 => d e0 := (algebraicIndependent_singleton_iff 0).2 he0
  have h2 : Transcendental (Algebra.adjoin C (Set.range fun _ : Fin 1 => d e0)) (d e) := by
    rw [Set.range_const]
    exact fun h3 => he (intermediateFieldIffIsAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h3))
  have h3 := (AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩).comp (finSuccEquiv 1) (finSuccEquiv 1).injective
  have h4 : ((fun o : Option (Fin 1) => o.elim (d e) fun _ => d e0) ∘ finSuccEquiv 1) = ![d e, d e0] := by
    funext i
    fin_cases i <;> rfl
  rw [h4] at h3
  exact hH (algebraicIndependent_iff.1 h3 H hz)

end Rank

section Ultra

theorem evalEqGerm {C σ : Type} [Field C] (G : MvPolynomial σ (UnlikelyIntersections.Z.DualNumberInProof C)) : ∃ subalgebraInProof_8 : ℕ → MvPolynomial σ C,
    ∀ (F : Type) [Field F] (φ : C →+* F) (y : ℕ → σ → F),
      eval₂ (dualNumber_9 φ) (mulEqDiagonal y) G = Germ.ofFun fun m => eval₂ φ (y m) (subalgebraInProof_8 m) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    induction a using Germ.inductionOn with
    | _ c => exact ⟨fun m => MvPolynomial.C (c m), fun F _ φ y => by simp only [eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨fun m => p' m + q' m, fun F _ φ y => by simp only [eval₂_add, hp, hq]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨fun m => p' m * X i, fun F _ φ y => by simp only [eval₂_mul, eval₂_X, hp]; rfl⟩

theorem ringHomGermEq {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    (dualNumber_9 g).comp (dualNumber_9 f) = dualNumber_9 (g.comp f) :=
  RingHom.ext fun a => Germ.inductionOn a fun _ => rfl

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

theorem algSSubalgebraLe (h4 : MvPowerSeriesMonomialCondition) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ℕ → ι → F) (y : ℕ → ι → F')
    (f : κ → ι) (h : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι C, aeval (x m) G = 0 →
      eval₂ ((algebraMap C' F').comp φ) (y m) G = 0) : letIAlgS C' (fun m k => y m (f k)) ≤ letIAlgS C x := by
  let _ := algS C F
  let _ := algS C' F'
  refine keyRangeLe h4 (dualNumber_9 φ) (mulEqDiagonal x) (mulEqDiagonal y) f fun G hG => ?_
  obtain ⟨subalgebraInProof_8, monicInProof_33⟩ := evalEqGerm G
  have h1 : eval₂ (dualNumber_9 (algebraMap C F)) (mulEqDiagonal x) G = 0 := hG
  change eval₂ ((dualNumber_9 (algebraMap C' F')).comp (dualNumber_9 φ)) (mulEqDiagonal y) G = 0
  rw [monicInProof_33] at h1
  rw [ringHomGermEq, monicInProof_33]
  refine (UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory.dualNumberIff _).2 ?_
  filter_upwards [h, (UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory.dualNumberIff _).1 h1] with m h2 h3
  exact h2 _ h3

def coeffEqSupport (F : Type) [Field F] : F →+* UnlikelyIntersections.Z.DualNumberInProof F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

theorem algSMapZeroLe (h4 : MvPowerSeriesMonomialCondition) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ι → F) (y : ι → F')
    (f : κ → ι) (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    letIAlgS C' (fun (_ : ℕ) k => y (f k)) ≤ aevalLeMul C x := by
  let _ := algS C' F'
  refine keyRangeLe h4 ((coeffEqSupport C').comp φ) x (fun i => coeffEqSupport F' (y i)) f fun G hG => ?_
  have h1 := congrArg (coeffEqSupport F') (h G hG)
  rw [map_zero, eval₂_comp_left] at h1
  exact h1

def ArithmeticSubmoduleMatrixCondition (C : Type) {A κ : Type} [Field C] [CommRing A] [Algebra C A] (g : κ → A) (f : A) : Prop :=
  ∃ p ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g),
    ∃ q ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g), q ≠ 0 ∧ f * q = p

theorem cardBound_258 {A ι κ : Type} [CommRing A] [Algebra C A] [Fintype κ] (ψ : A →ₐ[C] F) (hψ : Function.Injective ψ)
    (g : ℕ → κ → A) (f : ℕ → ι → A) (h : ∀ i, ∀ᶠ m in hyp, ArithmeticSubmoduleMatrixCondition C (g m) (f m i)) :
    letIAlgS C (fun m i => ψ (f m i)) ≤ Fintype.card κ := by
  let _ := algS C F
  refine cardBound_32 _ (mulEqDiagonal fun m k => ψ (g m k)) fun i => ?_
  have hlinImpl : ∀ c : ℕ → Option κ → C, (Germ.ofFun fun m => ψ (∑ o, c m o • Option.elim o 1 (g m)) : UnlikelyIntersections.Z.DualNumberInProof F) ∈
      intermediateFieldInProof_33 (UnlikelyIntersections.Z.DualNumberInProof C) (Set.range (mulEqDiagonal fun m k => ψ (g m k))) := fun c => by
    have he : (fun m => ψ (∑ o, c m o • Option.elim o 1 (g m))) =
        ∑ o, (fun m => algebraMap C F (c m o)) * fun m => ψ (Option.elim o 1 (g m)) := by
      funext m
      simp [Algebra.smul_def]
    change Germ.coeRingHom hyp _ ∈ _
    rw [he, map_sum]
    refine sum_mem fun o _ => ?_
    rw [map_mul]
    refine mul_mem ((intermediateFieldInProof_33 _ _).algebraMap_mem (Germ.ofFun fun m => c m o)) ?_
    cases o with
    | none =>
      simp only [Option.elim_none, map_one]
      exact one_mem _
    | some k => exact sSubsetIntermediateField _ ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory.existsArbitraryMono (β := (Option κ → C) × (Option κ → C))
    (Q := fun m c => ∑ o, c.2 o • Option.elim o 1 (g m) ≠ 0 ∧
      f m i * ∑ o, c.2 o • Option.elim o 1 (g m) = ∑ o, c.1 o • Option.elim o 1 (g m)) ((h i).mono (by
    rintro m ⟨p, hp, q, hq, h0, h1⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hp
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hq
    exact ⟨(a, b), h0, h1⟩))
  refine fMemK (hlinImpl fun m => (c m).1) (hlinImpl fun m => (c m).2) (fun h0 => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := (hc.and ((UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory.dualNumberIff _).1 h0)).exists
    exact h1.1 (hψ (h2.trans (map_zero ψ).symm))
  · refine Germ.coe_eq.2 (hc.mono fun m hm => ?_)
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hm.2)

end Ultra

section Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isRatLeSqrt (h2 : B2Impl) (B L : Submodule ℤ (ι → ℤ)) {κ : Type} [Fintype κ] (a : κ → ι → ℤ)
    (h : ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) :
    ∃ T : Finset κ, finrankInProof_8 (B ⊔ L) ≤ T.card + finrankInProof_8 B ∧
      ∀ lam : T → ℤ, (fun j => ∑ l, lam l * a l j) ∈ B → lam = 0 := by
  classical
  obtain ⟨T, hT, hind⟩ := (h2 ι B L).2.2.2.2.2 κ a h
  refine ⟨T, hT, fun lam hlam => funext fun l => ?_⟩
  have := hind ℚ (fun k => if hk : k ∈ T then (lam ⟨k, hk⟩ : ℚ) else 0) (Submodule.subset_span ⟨_, hlam, by
    funext j
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    simp⟩) l l.2
  simpa using this

theorem singleIdentity_43 (h2 : B2Impl) (n1 : submoduleMatrix) (B : Submodule ℤ (ι → ℤ)) : ∃ (E : Finset ι) (r : ℕ), 0 < r ∧
    E.card + finrankInProof_8 B = Fintype.card ι ∧
      ∀ j, ∃ v : ι → ℤ, (∀ i, i ∉ E → v i = 0) ∧ Pi.single j (r : ℤ) - v ∈ B := by
  obtain ⟨E, hE, hsup⟩ := (h2 ι B B).2.2.1
  have h1 := n1 ι (fun i => i ∈ E) (fun i k => i = k) eq_equivalence fun _ _ h => h ▸ id
  have hmem : ∀ v ∈ submoduleInProof_384 E, ∀ i, i ∉ E → v i = 0 := fun v hvImpl i hi => by
    have := (h1.1 v).1 hvImpl i hi
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun k hk hki => absurd (by simpa using hk) (Ne.symm hki)] at this
  have hbot : B ⊓ submoduleInProof_384 E = ⊥ := eq_bot_iff.2 fun v hvImpl => hsup v hvImpl.1 (hmem v hvImpl.2)
  have hrk := (h2 ι B (submoduleInProof_384 E)).1
  rw [hbot, (h1.2.2.2.2 E).1, show finrankInProof_8 (⊥ : Submodule ℤ (ι → ℤ)) = 0 from finrank_bot _ _] at hrk
  obtain ⟨r, hr, hallImpl⟩ := (h2 ι (B ⊔ submoduleInProof_384 E) B).2.2.2.1 (by omega)
  refine ⟨E, r, hr, hE, fun j => ?_⟩
  obtain ⟨b, hb, v, hvImpl, hbv⟩ := Submodule.mem_sup.1 (hallImpl (Pi.single j 1))
  refine ⟨v, hmem v hvImpl, ?_⟩
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at hbv
  rwa [← hbv, add_sub_cancel_right]

end Lattice

theorem equivalenceGt_2 (n2Impl : submoduleMatrix_16) {α : Type} (x : α → ℂ) : Equivalence fun i k => ∃ N, DiscriminantCondition N (x i) (x k) :=
  ⟨fun i => ⟨1, n2Impl.1 (x i)⟩, fun ⟨N, h⟩ => ⟨N, (n2Impl.2.1 N _ _ h).1⟩, fun ⟨N, h⟩ ⟨M, h'⟩ =>
    (n2Impl.2.2.1 N M _ _ _ h h').imp fun _ h => h.2⟩

theorem isAlgebraicIff_4 (u : ℂ) : IsAlgebraic ℚ u ↔ ∃ c : AlgebraicNumbersImpl, algebraMap AlgebraicNumbersImpl ℂ c = u :=
  ⟨fun h => ⟨⟨u, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨c, h⟩ => h ▸ mem_algebraicClosure_iff.1 c.2⟩

def subalgebraInProof_260 : subringInProof_2 →ₐ[ℂ] subalgebraInProof_6 := IsScalarTower.toAlgHom ℂ subringInProof_2 subalgebraInProof_6

theorem injectiveSubalgebra : Function.Injective subalgebraInProof_260 := IsFractionRing.injective subringInProof_2 subalgebraInProof_6

def mvPowerSeriesCoeff (s : IooCarrier) : subringInProof_2 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : IooCarrier => ℂ) s).comp subringInProof_2.val

theorem fEqG_40 {f g : subringInProof_2} (h : ∀ s, mvPowerSeriesCoeff s f = mvPowerSeriesCoeff s g) : f = g := Subtype.ext (funext h)

theorem algebraMapIff_5 {f : subringInProof_2} : CsImpl f ↔ ∃ c, algebraMap ℂ subringInProof_2 c = f :=
  exists_congr fun _ => ⟨fun h => fEqG_40 fun s => (h s).symm, fun h _ => h ▸ rfl⟩

theorem evalAlgebraMapInProof_3 {σ : Type} (f : σ → subringInProof_2) (G : MvPolynomial σ AlgebraicNumbersImpl) (s : IooCarrier) :
    mvPowerSeriesCoeff s (eval₂ ((algebraMap ℂ subringInProof_2).comp (algebraMap AlgebraicNumbersImpl ℂ)) f G) = aeval (fun i => (f i : IooCarrier → ℂ) s) G :=
  eval₂_comp_left (mvPowerSeriesCoeff s : subringInProof_2 →+* ℂ) _ f G

theorem evalEqZero_120 {σ : Type} (f : σ → subringInProof_2) (G : MvPolynomial σ AlgebraicNumbersImpl)
    (h : ∀ s : IooCarrier, aeval (fun i => (f i : IooCarrier → ℂ) s) G = 0) :
    eval₂ ((algebraMap ℂ subalgebraInProof_6).comp (algebraMap AlgebraicNumbersImpl ℂ)) (toM f) G = 0 := by
  have h1 : eval₂ ((algebraMap ℂ subringInProof_2).comp (algebraMap AlgebraicNumbersImpl ℂ)) f G = 0 :=
    fEqG_40 fun s => by rw [evalAlgebraMapInProof_3, h s, map_zero]
  have h2 := congrArg (algebraMap subringInProof_2 subalgebraInProof_6) h1
  rwa [map_zero, eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2

end

end SubmoduleDimCondition.submoduleSubmodule_2
