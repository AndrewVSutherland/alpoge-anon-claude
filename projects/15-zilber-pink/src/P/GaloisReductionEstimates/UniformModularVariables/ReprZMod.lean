module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisReductionEstimates.UniformModularVariables.LocIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.SqrtLeAdd
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace MkAddMkReprSumSelfTheory

theorem zModIdentity_167 {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : expIdentity D q) :
    ρ (lieLeNorm b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold lieLeNorm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem reprIdentity {q : ℕ} (b : Module.Basis D ℤ O) (x : expIdentity D q) (j : D) :
    b.repr (lieLeNorm b x) j = ((x j).val : ℤ) := by
  unfold lieLeNorm
  rw [Module.Basis.repr_sum_self]

theorem expIdentityEqZMod_3 {q q' : ℕ} (b : Module.Basis D ℤ O) (x : expIdentity D q) (y : expIdentity D q') (v : ℕ) (j : D) :
    expIdentity_3 b x (-(v : ℤ) • lieLeNorm b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • lieLeNorm b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, reprIdentity]

theorem locIdentity_24 {Γ : Type} (g : mixedRenamingGroup) {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (P : Γ → Prop) :
    eventProbability (fun ω => P (moveVar g Z ω)) = eventProbability (fun ω => P (Z ω)) :=
  locIdentity_2 g (hZImpl.comp P)

theorem reprEqOne {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def zMod_47 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem surjectiveZMod_4 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (zMod_47 b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, reprEqOne, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end MkAddMkReprSumSelfTheory

open MkAddMkReprSumSelfTheory

theorem sqrtBound_19 (b : Module.Basis D ℤ O) [Nonempty D] {q bbImpl k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ bbImpl) (hbq : bbImpl ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * bbImpl) (hq' : q' = q / Nat.sqrt q)
    {L : MixedSampleSpace → expIdentity D q} (hL : IsUniformLocal L) :
    ∃ (X : MixedSampleSpace → expIdentity D q₀) (Y : MixedSampleSpace → expIdentity D q'), IsUniformLocal (pairVariables X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ bbImpl → ∀ ρ : O →+* ZMod m, ∃ E E₀ : MixedSampleSpace → ZMod m,
        IsUniformLocal (pairVariables E E₀) ∧ Indep E₀ (pairVariables L E) ∧
        eventProbability (fun ω => E ω ≠ ρ (lieLeNorm b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        eventProbability (fun ω => E₀ ω ≠ ρ (lieLeNorm b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / bbImpl ∧
        ∀ v : ℕ, v ≤ k → eventProbability (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (lieLeNorm b (expIdentity_3 b (X ω) (-(v : ℤ) • lieLeNorm b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / bbImpl := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have hValueNonneg_33 := (iffCardSubmoduleIndep (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, contDiffAtInProof_19⟩ : ∃ ℓ : MixedSampleSpace → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : IsUniformLocal ℓ := contDiffAtInProof_19 ▸ hValueNonneg_33.1 j₀
  obtain ⟨X₁, Y₁, hPowIdentity_30, hE⟩ := sqrtLeAdd_2 (k := k) hb hbq hq₀ hq' hℓ
  have hEImpl := fun i : Fin bbImpl => hE (i.val + 1) i.isLt
  choose E E₀ hEi using hEImpl
  have hX₁ : Loc X₁ := (indepIff.1 hPowIdentity_30).1.1
  have hCoeffMemExpBound_2 : Loc Y₁ := (indepIff.1 hPowIdentity_30).2.1.1
  have hNormLeMul : ∀ i, Loc (E i) := fun i => (indepIff.1 (hEi i).1).1.1
  have hLocEqIndepIff : ∀ i, Loc (E₀ i) := fun i => (indepIff.1 (hEi i).1).2.1.1
  have hLocIdentity : Loc (pairVariables X₁ (pairVariables Y₁ (fun ω i => pairVariables (E i) (E₀ i) ω))) :=
    hX₁.evalEqZero (hCoeffMemExpBound_2.evalEqZero (Loc.productSubmodules fun i => (hEi i).1.1))
  obtain ⟨g, hSubmoduleEqBy_6, constantHImpl, -⟩ := locIdentity_15 (L := fun j ω => L ω j) hL (Z := fun _ : MixedSampleSpace => ())
    (AbsSubLeExpectEqSumDivCardTheory.indepGt hL.1) hℓ hLocIdentity
  have hOverEqArithmetic : MutuallyIndependent fun j => moveVar (g j) (pairVariables X₁ (pairVariables Y₁ (fun ω i => pairVariables (E i) (E₀ i) ω))) :=
    locLocGt constantHImpl (fun _ => Prod.snd)
  refine ⟨fun ω j => moveVar (g j) X₁ ω, fun ω j => moveVar (g j) Y₁ ω, ?_, ?_⟩
  · have hT : IsUniformLocal fun ω j => pairVariables (moveVar (g j) X₁) (moveVar (g j) Y₁) ω :=
      iffCardSubmoduleIndep.2 ⟨fun j => hPowIdentity_30.locInProof (g j), locLocGt hOverEqArithmetic (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ExportDependsOnTheory.submoduleIndep hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := hEi ⟨i, hm⟩
  have overInProof_24 : MutuallyIndependent fun j => pairVariables (moveVar (g j) (E ⟨i, hm⟩)) (moveVar (g j) (E₀ ⟨i, hm⟩)) :=
    locLocGt hOverEqArithmetic (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * moveVar (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * moveVar (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : IsUniformLocal fun ω j => pairVariables (moveVar (g j) (E ⟨i, hm⟩)) (moveVar (g j) (E₀ ⟨i, hm⟩)) ω :=
      iffCardSubmoduleIndep.2 ⟨fun j => hU.locInProof (g j), overInProof_24⟩
    exact hP.comp (cardEqFintypeCardCardSubtype (zMod_47 b ρ) (surjectiveZMod_4 b ρ))
  · have hIj : ∀ j, Indep (moveVar (g j) (E₀ ⟨i, hm⟩)) (pairVariables (fun ω => L ω j) (moveVar (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (moveVar (g j) (E₀ ⟨i, hm⟩)) (pairVariables (moveVar (g j) ℓ) (moveVar (g j) (E ⟨i, hm⟩))) := by
        refine (hI.locInProof (g j)).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [hSubmoduleEqBy_6 j] at hj
    have hAB : MutuallyIndependent fun j => pairVariables (moveVar (g j) (E₀ ⟨i, hm⟩)) (pairVariables (fun ω => L ω j) (moveVar (g j) (E ⟨i, hm⟩))) :=
      locLocGt constantHImpl (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (indepGt_13 hAB hIj).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc eventProbability (fun ω => ∑ j, ρ (b j) * moveVar (g j) (E ⟨i, hm⟩) ω ≠ ρ (lieLeNorm b (L ω)))
        ≤ eventProbability (fun ω => ∃ j ∈ Finset.univ, moveVar (g j) (E ⟨i, hm⟩) ω ≠
            (((moveVar (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zModIdentity_167]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (hSubmoduleEqBy_6 j) ω]
      _ ≤ ∑ j, eventProbability (fun ω => moveVar (g j) (E ⟨i, hm⟩) ω ≠ (((moveVar (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          sumBound_3 _ _
      _ = ∑ _j : D, eventProbability (fun ω => E ⟨i, hm⟩ ω ≠ submoduleInProof_2 (i + 1) (ResidueGeometry.lieLeNorm ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => locIdentity_24 (g j) ((hNormLeMul ⟨i, hm⟩).evalEqZero hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc eventProbability (fun ω => ∑ j, ρ (b j) * moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (lieLeNorm b (fun j => moveVar (g j) Y₁ ω)))
        ≤ eventProbability (fun ω => ∃ j ∈ Finset.univ, moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((moveVar (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zModIdentity_167]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, eventProbability (fun ω => moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠ (((moveVar (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          sumBound_3 _ _
      _ = ∑ _j : D, eventProbability (fun ω => E₀ ⟨i, hm⟩ ω ≠ submoduleInProof_2 (i + 1) (ResidueGeometry.lieLeNorm Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => locIdentity_24 (g j) ((hLocEqIndepIff ⟨i, hm⟩).evalEqZero hCoeffMemExpBound_2)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / bbImpl := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v hvImpl
    calc eventProbability (fun ω => ∑ j, ρ (b j) * moveVar (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (lieLeNorm b (expIdentity_3 b (fun j => moveVar (g j) X₁ ω) (-(v : ℤ) • lieLeNorm b (fun j => moveVar (g j) Y₁ ω)))))
        ≤ eventProbability (fun ω => ∃ j ∈ Finset.univ, moveVar (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((moveVar (g j) X₁ ω + ((-(v : ℤ) * ((moveVar (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [zModIdentity_167]
          simp only [expIdentityEqZMod_3]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, eventProbability (fun ω => moveVar (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * moveVar (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((moveVar (g j) X₁ ω + ((-(v : ℤ) * ((moveVar (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          sumBound_3 _ _
      _ = ∑ _j : D, eventProbability (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            submoduleInProof_2 (i + 1) (ResidueGeometry.lieLeNorm (mvPolynomialPolynomial_2 X₁ fun ω' => -(v : ℤ) * ResidueGeometry.lieLeNorm Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => locIdentity_24 (g j) ((hNormLeMul ⟨i, hm⟩).evalEqZero ((hLocEqIndepIff ⟨i, hm⟩).evalEqZero (hX₁.evalEqZero hCoeffMemExpBound_2)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / bbImpl := Finset.sum_le_sum fun _ _ => h3 v hvImpl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ZeroFreeHalfPlane.Field
