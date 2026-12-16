module
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod3
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def zMod_50 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def zMod_238 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace BijectiveIffHasInverseBijectiveIdTheory

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

section ZModCarrier

theorem zModIdentity_345 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem zModIdentity_328 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem bijectiveGtZMod_4 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => zMod_50 t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [zMod_50]

theorem bijectiveGtZMod_8 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => zMod_238 ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [zMod_238, hk]

end ZModCarrier

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' submoduleInProof_35 : σ → ℕ)

def zMod_240 (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  zMod_74 N ch q q' submoduleInProof_35 (p.2, zModCarrier_2 N ch q q' p.1)

def zModSubmodule_3 {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35 :=
  (zMod_50 t p.1 d, p.2)

theorem zModIdentity_227 {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) (d : Δ) :
    zMod_240 N ch q q' submoduleInProof_35 (zModSubmodule_3 N ch q q' submoduleInProof_35 t p d) = zMod_50 t (zMod_240 N ch q q' submoduleInProof_35 p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [zMod_240, zModSubmodule_3, zMod_74, zModCarrier_2, zMod_50, hk, ht d k hk]
  · simp only [zMod_240, zModSubmodule_3, zMod_74, zModCarrier_2, zMod_50, dif_neg hk]
    exact zModIdentity_345 (by simp [isClosedLe, hk]) _ _

theorem zModIdentity_234 [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) :
    zMod_238 ch a (zMod_240 N ch q q' submoduleInProof_35 p) = zMod_238 ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [zMod_238, hk]
  · simp only [zMod_238, hk, if_false, zMod_240, zMod_74, dif_neg hk, zModCarrier_2]
    rw [zModIdentity_328 (by simp [isClosedLe, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem zModGt_74 (X : MixedSampleSpace → (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35)
    (hX : IsUniformLocal X) : IsUniformLocal fun o => zMod_240 N ch q q' submoduleInProof_35 (X o) := by
  have hX' : IsUniformLocal (pairVariables (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := indepIff.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => zModCarrier_2 N ch q q' (X o).1) :=
    h3.symm.mono (submoduleInjectiveSubmodule _) (fun a b hab => congrArg (zModCarrier_2 N ch q q') hab)
  have hp : IsUniformLocal (pairVariables (fun o => (X o).2) (fun o => zModCarrier_2 N ch q q' (X o).1)) :=
    indepIff.mpr ⟨h2, bijectiveGt_2 N ch q q' _ h1, hi⟩
  exact zModGt_28 N ch q q' submoduleInProof_35 _ hp

def famZMod_26 {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    FamImpl w ((∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) :=
  FamilyOperations.add (y.comapSubmodule (zMod_240 N ch q q' submoduleInProof_35) (zModGt_74 N ch q q' submoduleInProof_35))
    (FamilyOperations.distDistBound ρ Prod.snd FamilyOperations.aevalIff)

theorem pushEqSubmodule {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) (hZImpl : IsUniformLocal Z) :
    (FamilyOperations.push (famZMod_26 N ch q q' submoduleInProof_35 y ρ)).Y Z = (famZMod_13 N ch q q' submoduleInProof_35 y ρ).Y Z := by
  obtain ⟨U, hU, hCardEqCardLeUniv_2⟩ := isRatLeSqrt (ZModSubmoduleCarrier N ch q submoduleInProof_35) (show Loc Z ∧ _ from hZImpl).1
  have hex : ∃ U : MixedSampleSpace → ZModSubmoduleCarrier N ch q submoduleInProof_35, IsUniformLocal (pairVariables Z U) :=
    ⟨U, indepIff.mpr ⟨hZImpl, hU, hCardEqCardLeUniv_2.symm⟩⟩
  have hs : IsUniformLocal (pairVariables hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := indepIff.mp hex.choose_spec
    exact indepIff.mpr ⟨h2, h1, h3.symm⟩
  rw [famZModEqZMod N ch q q' submoduleInProof_35 y ρ hex.choose Z hs]
  show FamilyOperations.submoduleInProof_145 (famZMod_26 N ch q q' submoduleInProof_35 y ρ) Z = _
  unfold FamilyOperations.submoduleInProof_145
  rw [dif_pos hex]
  show projFixedByStabilizer Z (y.Y (fun o => zMod_240 N ch q q' submoduleInProof_35 (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => hex.choose o)) = _
  rw [xIdentity]
  rfl

theorem pushFamZMod_3 {w : PairMemDomUpperData} (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    FamilyOperations.CondSuccCondition (FamilyOperations.push (famZMod_26 N ch q q' submoduleInProof_35 y ρ)) (famZMod_13 N ch q q' submoduleInProof_35 y ρ) 0 := by
  intro Z hZImpl
  rw [pushEqSubmodule N ch q q' submoduleInProof_35 y ρ Z hZImpl, dist_self]

end Box

end BijectiveIffHasInverseBijectiveIdTheory

theorem zModSubmodule_2 {w : PairMemDomUpperData} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]
    (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : FamImpl w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (zMod_50 t) y η δ) : Le (zMod_50 t) (famZMod_13 N ch q q' submoduleInProof_35 y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => BijectiveIffHasInverseBijectiveIdTheory.zModSubmodule_3 N ch q q' submoduleInProof_35 t a d :=
    fun d => (BijectiveIffHasInverseBijectiveIdTheory.bijectiveGtZMod_4 t d).prodMap Function.bijective_id
  have hF : Le (BijectiveIffHasInverseBijectiveIdTheory.zModSubmodule_3 N ch q q' submoduleInProof_35 t)
      (y.comapSubmodule (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35) (BijectiveIffHasInverseBijectiveIdTheory.zModGt_74 N ch q q' submoduleInProof_35)) η δ := by
    refine ⟨hb, fun A X modInProof => ?_⟩
    obtain ⟨hA, hX, hi⟩ := indepIff.mp modInProof
    have hgA : IsUniformLocal (pairVariables (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (A o)) X) :=
      indepIff.mpr ⟨BijectiveIffHasInverseBijectiveIdTheory.zModGt_74 N ch q q' submoduleInProof_35 A hA, hX,
        hi.mono (fun a b hab => congrArg (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35) hab)
          (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule X)⟩
    have hfunImpl : (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (BijectiveIffHasInverseBijectiveIdTheory.zModSubmodule_3 N ch q q' submoduleInProof_35 t (A o) (X o))) =
        fun o => zMod_50 t (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (A o)) (X o) :=
      funext fun o => BijectiveIffHasInverseBijectiveIdTheory.zModIdentity_227 N ch q q' submoduleInProof_35 t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (BijectiveIffHasInverseBijectiveIdTheory.zModSubmodule_3 N ch q q' submoduleInProof_35 t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [hfunImpl]
    exact hy
  have hP : Le (BijectiveIffHasInverseBijectiveIdTheory.zModSubmodule_3 N ch q q' submoduleInProof_35 t)
      (FamilyOperations.distDistBound ρ Prod.snd (FamilyOperations.aevalIff : FamImpl w ((∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) ×
        ZModSubmoduleCarrier N ch q submoduleInProof_35))) (FamilyOperations.aevalIff : FamImpl w Δ) 0 :=
    FamilyOperations.ActHcommTheory.actAevalIff_2 hb ρ Prod.snd (fun _ _ => rfl)
  have hn : FamilyOperations.CondSuccCondition (FamilyOperations.add η FamilyOperations.aevalIff) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [boxEqTop, dist_self]
  have hH := FamilyOperations.actInProof_2 (FamilyOperations.eNNRealBound hF hP) hn
  have hpushImpl := FamilyOperations.pushInProof (hMap_290 := zMod_50 t) (fun d => BijectiveIffHasInverseBijectiveIdTheory.bijectiveGtZMod_4 t d)
    (fun _ _ => rfl) hH
  exact FamilyOperations.actInProof (FamilyOperations.actInProof_3 hpushImpl (BijectiveIffHasInverseBijectiveIdTheory.pushFamZMod_3 N ch q q' submoduleInProof_35 y ρ)) (by norm_num)

theorem zModSubmodule_5 {w : PairMemDomUpperData} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]
    (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : FamImpl w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (zMod_238 ch) ξ y δ) :
    Le (zMod_238 ch) ξ (famZMod_13 N ch q q' submoduleInProof_35 y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => zMod_238 ch a p.1 :=
    fun p => BijectiveIffHasInverseBijectiveIdTheory.bijectiveGtZMod_8 ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) => zMod_238 ch a p.1) ξ
      (y.comapSubmodule (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35) (BijectiveIffHasInverseBijectiveIdTheory.zModGt_74 N ch q q' submoduleInProof_35)) δ := by
    refine ⟨hb, fun A X modInProof => ?_⟩
    obtain ⟨hA, hX, hi⟩ := indepIff.mp modInProof
    have hSubmoduleSubfieldIdentity_2 : IsUniformLocal (pairVariables A fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (X o)) :=
      indepIff.mpr ⟨hA, BijectiveIffHasInverseBijectiveIdTheory.zModGt_74 N ch q q' submoduleInProof_35 X hX,
        hi.mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule A)
          (fun a b hab => congrArg (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35) hab)⟩
    have hfunImpl : (fun o => zMod_238 ch (A o) (X o).1) =
        fun o => zMod_238 ch (A o) (BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (X o)) :=
      funext fun o => (BijectiveIffHasInverseBijectiveIdTheory.zModIdentity_234 N ch q q' submoduleInProof_35 (A o) (X o)).symm
    have hy := h.2 A _ hSubmoduleSubfieldIdentity_2
    show dist (ξ.Y A ⊞₂ y.Y (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (X o)))
      (ξ.Y (fun o => zMod_238 ch (A o) (X o).1) ⊞₂ y.Y (fun o => BijectiveIffHasInverseBijectiveIdTheory.zMod_240 N ch q q' submoduleInProof_35 (X o))) ≤ δ
    rw [hfunImpl]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35) => zMod_238 ch a p.1)
      (FamilyOperations.aevalIff : FamImpl w (∀ k, ZMod (Q k)))
      (FamilyOperations.distDistBound ρ Prod.snd (FamilyOperations.aevalIff : FamImpl w ((∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) ×
        ZModSubmoduleCarrier N ch q submoduleInProof_35))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : FamilyOperations.CondSuccCondition (FamilyOperations.add ξ FamilyOperations.aevalIff) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [boxEqTop, dist_self]
  have hH := FamilyOperations.actInProof_3 (FamilyOperations.eNNRealBound hF hP) hn
  have hpushImpl := FamilyOperations.pushInProof_2 (hMap_290 := zMod_238 ch) (fun _ _ => rfl) hH
  exact FamilyOperations.actInProof (FamilyOperations.actInProof_2 hpushImpl (BijectiveIffHasInverseBijectiveIdTheory.pushFamZMod_3 N ch q q' submoduleInProof_35 y ρ)) (by norm_num)

end ArtinLSeries
