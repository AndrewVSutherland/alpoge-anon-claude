import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ComputableAlgebraicNumbersSatData
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

namespace submoduleInProof_184

def ringHomEqSupport (b c j : ℕ) : ℕ := c / b ^ j % b

def measureInProof_2 (g r c j i : ℕ) : ℕ := ringHomEqSupport r (ringHomEqSupport (r ^ g * r ^ g) c j / r ^ g) i

def submoduleInProof_8 (g r c j i : ℕ) : ℕ := ringHomEqSupport r (ringHomEqSupport (r ^ g * r ^ g) c j % r ^ g) i

def rangeIdentity_3 (g t d j i : ℕ) : ℤ := (ringHomEqSupport (2 * t + 1) (ringHomEqSupport ((2 * t + 1) ^ g) d j) i : ℤ) - t

def existsCastSubmatrix (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * rangeIdentity_3 g t d j i + measureInProof_2 g r c j i) * (r * rangeIdentity_3 g t d j i' + measureInProof_2 g r c j i')).sum

def rangeMeasure (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (measureInProof_2 g r c j i + 2 * r * rangeIdentity_3 g t d j i) * submoduleInProof_8 g r c j i).sum).sum

def residueIdentity (ζ : AlgebraicNumbers) (z : ℤ) : AlgebraicNumbers := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def algebraicIndependentEqZero (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def submoduleInProof_2 (ζ : AlgebraicNumbers) (g r l c t : ℕ) (L : List (List ℤ)) : AlgebraicNumbers :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if existsCastSubmatrix g r l c t d = L then residueIdentity ζ (rangeMeasure g r l c t d) else 0).sum

def submatrixIdentity_2 (ζ : AlgebraicNumbers) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × AlgebraicNumbers) :=
  if algebraicIndependentEqZero g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (ringHomEqSupport (r ^ g * r ^ g) c), submoduleInProof_2 ζ g r l c (algebraicIndependentEqZero g L) L) else []

def aaImpl (ζ : AlgebraicNumbers) (g r l N : ℕ) : List (List (List ℕ × AlgebraicNumbers)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    submatrixIdentity_2 ζ g r l N (existsCastSubmatrix g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem computableGt_147 (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => ringHomEqSupport (r x) (c x) (j x) := affineHeightIdeal.isIntegralIdeal (affineHeightIdeal.evalLePow b (affineHeightIdeal.pow a e)) a

@[fun_prop] theorem computableGtMeasure (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => measureInProof_2 (g x) (r x) (c x) (j x) (i x) :=
  computableGt_147 b (affineHeightIdeal.evalLePow (computableGt_147 (affineHeightIdeal.mul (affineHeightIdeal.pow b a) (affineHeightIdeal.pow b a)) e f) (affineHeightIdeal.pow b a)) h

@[fun_prop] theorem computableGt_128 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => submoduleInProof_8 (g x) (r x) (c x) (j x) (i x) :=
  computableGt_147 b (affineHeightIdeal.isIntegralIdeal (computableGt_147 (affineHeightIdeal.mul (affineHeightIdeal.pow b a) (affineHeightIdeal.pow b a)) e f) (affineHeightIdeal.pow b a)) h

@[fun_prop] theorem computableGtRangeIdentity (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => rangeIdentity_3 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := affineHeightIdeal.add (affineHeightIdeal.mul (.const 2) b) (.const 1)
  exact affineHeightIdeal.computableGtSub_3 (affineHeightIdeal.natCast (computableGt_147 k (computableGt_147 (affineHeightIdeal.pow k a) e f) h)) (affineHeightIdeal.natCast b)

@[fun_prop] theorem computableGt_220 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => existsCastSubmatrix (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold existsCastSubmatrix
  fun_prop

@[fun_prop] theorem computableGtRangeMeasure (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => rangeMeasure (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold rangeMeasure
  fun_prop

@[fun_prop] theorem computableGt_17 (a : Computable g) (b : Computable L) :
    Computable fun x => algebraicIndependentEqZero (g x) (L x) := by
  unfold algebraicIndependentEqZero
  fun_prop

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {ζ : α → AlgebraicNumbers}

@[fun_prop] theorem computableGtResidueIdentity {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => residueIdentity (ζ x) (z x) :=
  affineHeightIdeal.computableGtMul_2 (affineHeightIdeal.computableGtPow_6 a (affineHeightIdeal.computableGtToNat b)) (affineHeightIdeal.computableGtPow_6 (affineHeightIdeal.computableGt_4 a) (affineHeightIdeal.computableGtToNat (affineHeightIdeal.computableGt_15 b)))

@[fun_prop] theorem computableGtSubmodule (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => submoduleInProof_2 (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => existsCastSubmatrix (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => residueIdentity (ζ y.1) (rangeMeasure (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact affineHeightIdeal.computableGtSum_3 (affineHeightIdeal.map (by fun_prop) (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computableGt_274 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => submatrixIdentity_2 (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (ringHomEqSupport (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    affineHeightIdeal.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    submoduleInProof_2 (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (algebraicIndependentEqZero (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact affineHeightIdeal.computableGt_2 (affineHeightIdeal.idealBound (computableGt_17 a k) h) (affineHeightIdeal.map (by fun_prop) (u.pair v)) (.const [])

theorem computableGt_168 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => aaImpl (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => submatrixIdentity_2 (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (existsCastSubmatrix (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact affineHeightIdeal.computableGtFlatMap (by fun_prop) (affineHeightIdeal.map (by fun_prop) u)

end

theorem rangeEqOfFn {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem rangeEqSum_3 {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [rangeEqOfFn e, List.sum_ofFn]

variable {g r l t : ℕ}

def auxData (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → toLexInProof (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ixImpl g r).symm)

theorem powEqMeasure_3 (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    ringHomEqSupport (r ^ g * r ^ g) c j = ixImpl g r (auxData g r l c j) ∧
      ∀ i : Fin g, measureInProof_2 g r c j i = (auxData g r l c j).1 i ∧ submoduleInProof_8 g r c j i = (auxData g r l c j).2 i := by
  refine ⟨by simp [auxData, ringHomEqSupport], fun i => ⟨rfl, rfl⟩⟩

def efImpl (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := rangeIdentity_3 g t d j i

def powBoundCastInjective (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem injectiveIff_3 : Function.Injective (efImpl g t l) ∧ ∀ f, f ∈ powBoundCastInjective g l t ↔ ∃ d, efImpl g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : efImpl g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [powBoundCastInjective, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [powBoundCastInjective, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def valGt (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem injectiveValGt : Function.Injective (valGt (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem valGtEqToNat (M : Fin g → Fin g → ℤ) : algebraicIndependentEqZero g (valGt M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (rangeEqSum_3 fun i => by simp [valGt])

theorem volumeIdentity_2 (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    existsCastSubmatrix g r l c t d = valGt (cardEqT (auxData g r l c) (efImpl g t l d)) :=
  rangeEqOfFn fun i => rangeEqOfFn fun i' => rangeEqSum_3 fun j => by
    rw [((powEqMeasure_3 c j).2 i).1, ((powEqMeasure_3 c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : AlgebraicNumbers →+* k) (ζ : AlgebraicNumbers)

theorem residueIdentityEqPow (z : ℤ) : e (residueIdentity ζ z) = e ζ ^ z := by
  rw [residueIdentity, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem submoduleEqIsLocalRing (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (submoduleInProof_2 ζ g r l c t (valGt M)) = row (auxData g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, submoduleInProof_2, rangeEqSum_3 (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => efImpl g t l d) (fun d _ => (injectiveIff_3.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => injectiveIff_3.1 h) (fun f m => ((injectiveIff_3.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [volumeIdentity_2, apply_ite e, map_zero, residueIdentityEqPow]
  refine if_congr injectiveValGt.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact rangeEqSum_3 fun j => rangeEqSum_3 fun i => by
    rw [((powEqMeasure_3 c j).2 i).1, ((powEqMeasure_3 c j).2 i).2]
    rfl

theorem ofFnIdentity_2 (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((submatrixIdentity_2 ζ g r l N (valGt M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → toLexInProof (Fin g) r, x (List.ofFn fun j => ixImpl g r (m j)) * row m (e ζ) M = 0) := by
  rw [submatrixIdentity_2, valGtEqToNat]
  split_ifs with c
  · rw [List.map_map, ← (auxData g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (rangeEqSum_3 fun c => ?_)
    rw [← submoduleEqIsLocalRing e ζ c (Int.toNat_of_nonneg h).symm, ← rangeEqOfFn fun j => (powEqMeasure_3 c j).1]
    rfl
  · simp [c]

theorem sumNonneg_5 (m : Fin l → toLexInProof (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, cardEqT m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end submoduleInProof_184

open submoduleInProof_184 in
theorem ofFnEqZero [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] :
    ∃ A : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgebraicNumbers)), Computable A ∧
      ∀ (ζ : AlgebraicNumbers) (g r l N : ℕ) (k : Type) [Field k] (e : AlgebraicNumbers →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → toLexInProof (Fin g) r, x (List.ofFn fun j => ixImpl g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => aaImpl p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computableGt_168 (affineHeightIdeal.computableGt .fst) (affineHeightIdeal.computableGt (affineHeightIdeal.snd .fst))
    (affineHeightIdeal.snd (affineHeightIdeal.snd .fst)) (affineHeightIdeal.computableGt .snd) (affineHeightIdeal.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [aaImpl, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (auxData g r l).surjective m
    obtain ⟨d, rfl⟩ := ((injectiveIff_3 (t := N)).2 f).1 (by
      simp only [powBoundCastInjective, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((ofFnIdentity_2 e ζ N x (sumNonneg_5 _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [volumeIdentity_2]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [volumeIdentity_2 ⟨c, a⟩ ⟨d, b⟩]
    exact (ofFnIdentity_2 e ζ N x (sumNonneg_5 _ _)).2 (h _)

end ThetaConstants.K

end
