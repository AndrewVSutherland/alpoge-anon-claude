module

public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.BSubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {q q' submoduleInProof_35 M : ℕ} [NeZero q] [NeZero q'] [NeZero submoduleInProof_35] [NeZero M]

def submoduleZMod_101 (X₁ : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod submoduleInProof_35) (X' : MixedSampleSpace → ZMod q') : MixedSampleSpace → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)

def submoduleZMod_100 (r : MixedSampleSpace → ZMod submoduleInProof_35) (B'' : MixedSampleSpace → ZMod M) (X₁ : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod submoduleInProof_35) : MixedSampleSpace → ZMod (submoduleInProof_35 * M) :=
  fun o => (((r o).val + submoduleInProof_35 * (B'' o).val : ℕ) : ZMod (submoduleInProof_35 * M)) - ((X₁ o).val : ZMod (submoduleInProof_35 * M)) -
    ((E o).val : ZMod (submoduleInProof_35 * M))

def submoduleZMod_114 (r : MixedSampleSpace → ZMod submoduleInProof_35) (B'' : MixedSampleSpace → ZMod M) (X' : MixedSampleSpace → ZMod q') : MixedSampleSpace → ZMod (submoduleInProof_35 * M) :=
  fun o => (((r o).val + submoduleInProof_35 * (mvPolynomialPolynomial_2 B'' (lieLeNorm X') o).val : ℕ) : ZMod (submoduleInProof_35 * M))

theorem indicatorIdentityLtPow {a b : ℕ} (ha : a < submoduleInProof_35) (hb : b < M) : a + submoduleInProof_35 * b < submoduleInProof_35 * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : submoduleInProof_35 * (b + 1) ≤ submoduleInProof_35 * M := Nat.mul_le_mul (le_refl submoduleInProof_35) hb'
  rw [mul_add_one] at h1
  omega

def signType (t : ZMod submoduleInProof_35 × ZMod M) : ZMod (submoduleInProof_35 * M) := ((t.1.val + submoduleInProof_35 * t.2.val : ℕ) : ZMod (submoduleInProof_35 * M))

theorem signTypeEqSubmodule (t : ZMod submoduleInProof_35 × ZMod M) : (signType t).val = t.1.val + submoduleInProof_35 * t.2.val := by
  unfold signType
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (indicatorIdentityLtPow (ZMod.val_lt _) (ZMod.val_lt _))

theorem injectiveSignType : Function.Injective (signType (submoduleInProof_35 := submoduleInProof_35) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [signTypeEqSubmodule, signTypeEqSubmodule] at h'
  have hm : (s.1.val + submoduleInProof_35 * s.2.val) % submoduleInProof_35 = (t.1.val + submoduleInProof_35 * t.2.val) % submoduleInProof_35 := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne submoduleInProof_35)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def zMod_117 : ZMod submoduleInProof_35 × ZMod M ≃ ZMod (submoduleInProof_35 * M) :=
  Equiv.ofBijective signType ((Fintype.bijective_iff_injective_and_card _).2
    ⟨injectiveSignType, by simp [ZMod.card]⟩)

theorem finsuppIdentity (X₁ : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod submoduleInProof_35) (X' : MixedSampleSpace → ZMod q')
    (hU : IsUniformLocal (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : MixedSampleSpace → ZMod submoduleInProof_35) (B'' : MixedSampleSpace → ZMod M), IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := isRatLeSqrt (ZMod submoduleInProof_35 × ZMod M) hU.1
  have h2 : IsUniformLocal (pairVariables R (fun o => (X₁ o, E o, X' o))) := indepIff.2 ⟨hR, hU, hi⟩
  let e : (ZMod submoduleInProof_35 × ZMod M) × (ZMod q × ZMod submoduleInProof_35 × ZMod q') ≃
      ZMod submoduleInProof_35 × ZMod M × ZMod q' × ZMod q × ZMod submoduleInProof_35 :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, ExportDependsOnTheory.submoduleIndep h2 e⟩

variable {r : MixedSampleSpace → ZMod submoduleInProof_35} {B'' : MixedSampleSpace → ZMod M} {X₁ : MixedSampleSpace → ZMod q} {E : MixedSampleSpace → ZMod submoduleInProof_35} {X' : MixedSampleSpace → ZMod q'}

theorem bIndep_3 (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    IsUniformLocal (pairVariables r B'') ∧ Indep (pairVariables r B'') (pairVariables X' (pairVariables X₁ E)) := by
  let e1 : ZMod submoduleInProof_35 × ZMod M × ZMod q' × ZMod q × ZMod submoduleInProof_35 ≃
      (ZMod submoduleInProof_35 × ZMod M) × (ZMod q' × (ZMod q × ZMod submoduleInProof_35)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : IsUniformLocal (pairVariables (pairVariables r B'') (pairVariables X' (pairVariables X₁ E))) := ExportDependsOnTheory.submoduleIndep hU e1
  have hs := indepIff.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem bIndep_2 (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    IsUniformLocal (pairVariables r (mvPolynomialPolynomial_2 B'' (lieLeNorm X'))) ∧ Indep (pairVariables r (mvPolynomialPolynomial_2 B'' (lieLeNorm X'))) (pairVariables X' (pairVariables X₁ E)) := by
  obtain ⟨hu, hi⟩ := bIndep_3 hU
  exact Indep.mvPolynomialDvdAeval hu hi
    (fun z => (Equiv.refl (ZMod submoduleInProof_35)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem submoduleZModB (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    IsUniformLocal (submoduleZMod_114 r B'' X') ∧ Indep (submoduleZMod_114 r B'' X') (pairVariables X' (pairVariables X₁ E)) := by
  obtain ⟨hu, hi⟩ := bIndep_2 hU
  have hf : IsDeterminedBy (submoduleZMod_114 r B'' X') (pairVariables r (mvPolynomialPolynomial_2 B'' (lieLeNorm X'))) := by
    intro ω ω' h
    exact congrArg signType h
  exact ⟨ExportDependsOnTheory.submoduleIndep hu zMod_117, hi.mono hf (ExportDependsOnTheory.submoduleInjectiveSubmodule _)⟩

theorem submoduleZModB_2 (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    IsUniformLocal (submoduleZMod_100 r B'' X₁ E) ∧ Indep (submoduleZMod_100 r B'' X₁ E) (pairVariables X' (pairVariables X₁ E)) := by
  obtain ⟨hu, hi⟩ := bIndep_3 hU
  have hf : IsDeterminedBy (fun o => signType (r o, B'' o)) (pairVariables r B'') := fun ω ω' h => congrArg signType h
  have hIsUnitEqBy : IsUniformLocal (fun o => signType (r o, B'' o)) := ExportDependsOnTheory.submoduleIndep hu zMod_117
  have coeffReverse : Indep (fun o => signType (r o, B'' o)) (pairVariables X' (pairVariables X₁ E)) :=
    hi.mono hf (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  exact Indep.mvPolynomialDvdAeval hIsUnitEqBy coeffReverse (fun z => (Equiv.subRight ((z.2.1.val : ZMod (submoduleInProof_35 * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (submoduleInProof_35 * M)))))

theorem indepInProof_35 (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) : IsUniformLocal X₁ ∧ Indep X₁ (pairVariables E X') := by
  let e2 : ZMod submoduleInProof_35 × ZMod M × ZMod q' × ZMod q × ZMod submoduleInProof_35 ≃
      (ZMod q × (ZMod submoduleInProof_35 × ZMod q')) × (ZMod submoduleInProof_35 × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : IsUniformLocal (pairVariables (pairVariables X₁ (pairVariables E X')) (pairVariables r B'')) := ExportDependsOnTheory.submoduleIndep hU e2
  have hs := indepIff.1 (ExportDependsOnTheory.submoduleSubmoduleHA h)
  exact ⟨hs.1, hs.2.2⟩

theorem bIndep (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) : IsUniformLocal B'' ∧ Indep B'' X' := by
  let e3Impl : ZMod submoduleInProof_35 × ZMod M × ZMod q' × ZMod q × ZMod submoduleInProof_35 ≃
      (ZMod M × ZMod q') × (ZMod submoduleInProof_35 × (ZMod q × ZMod submoduleInProof_35)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : IsUniformLocal (pairVariables (pairVariables B'' X') (pairVariables r (pairVariables X₁ E))) := ExportDependsOnTheory.submoduleIndep hU e3Impl
  have hs := indepIff.1 (ExportDependsOnTheory.submoduleSubmoduleHA h)
  exact ⟨hs.1, hs.2.2⟩

theorem submoduleZMod_113 : IsDeterminedBy (submoduleZMod_101 X₁ E X') (pairVariables X' (pairVariables X₁ E)) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [submoduleZMod_101, h1, h2, h3]

theorem submoduleZMod_120 (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) : IsUniformLocal (submoduleZMod_101 X₁ E X') := by
  obtain ⟨hu, hi⟩ := indepInProof_35 hU
  have hm : submoduleZMod_101 X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((submoduleInProof_35 * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [submoduleZMod_101, add_assoc]
  rw [hm]
  exact (Indep.mvPolynomialDvdAeval hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((submoduleInProof_35 * z.2.val : ℕ) : ZMod q)))).1

theorem bGt (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    IsUniformLocal (fun o => (r o, B'' o, X' o, pairVariables X₁ E o)) ∧
    IsUniformLocal (mvPolynomialPolynomial_2 B'' (lieLeNorm X')) ∧ Indep (mvPolynomialPolynomial_2 B'' (lieLeNorm X')) r ∧
    IsUniformLocal (submoduleZMod_114 r B'' X') ∧ Indep (submoduleZMod_114 r B'' X') (pairVariables X₁ E) ∧
    IsUniformLocal (submoduleZMod_101 X₁ E X') ∧ Indep (submoduleZMod_101 X₁ E X') (submoduleZMod_100 r B'' X₁ E) ∧
    Indep (submoduleZMod_100 r B'' X₁ E) (pairVariables X' (pairVariables X₁ E)) ∧
    IsDeterminedBy (pairVariables r (pairVariables B'' (pairVariables X₁ E))) (pairVariables (submoduleZMod_100 r B'' X₁ E) (pairVariables X₁ E)) := by
  have hV := bIndep_2 hU
  have hVs := indepIff.1 hV.1
  have hW := submoduleZModB hU
  have hB := submoduleZModB_2 hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 _ _), submoduleZMod_120 hU,
    hB.2.symm.mono submoduleZMod_113 (ExportDependsOnTheory.submoduleInjectiveSubmodule _), hB.2, ?_⟩
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [submoduleZMod_100] at h1
  rw [h2, h3] at h1
  have hd : signType (r ω, B'' ω) = signType (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := injectiveSignType hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem submoduleZModEqSubmodule (o : MixedSampleSpace) : lieLeNorm (submoduleZMod_114 r B'' X') o = ((r o).val : ℤ) + (submoduleInProof_35 : ℤ) * lieLeNorm (mvPolynomialPolynomial_2 B'' (lieLeNorm X')) o := by
  show ((signType (r o, mvPolynomialPolynomial_2 B'' (lieLeNorm X') o)).val : ℤ) =
    ((r o).val : ℤ) + (submoduleInProof_35 : ℤ) * ((mvPolynomialPolynomial_2 B'' (lieLeNorm X') o).val : ℤ)
  rw [signTypeEqSubmodule]
  push_cast
  ring

theorem submoduleZModLeSubmodule (hU : IsUniformLocal (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    eventProbability (fun o => lieLeNorm (submoduleZMod_114 r B'' X') o ≠ ((submoduleZMod_100 r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * lieLeNorm (submoduleZMod_101 X₁ E X') o) ≤
      2 * submoduleInProof_35 * q' / q + q' / M + q / (submoduleInProof_35 * M) := by
  obtain ⟨hBuImpl, hBX⟩ := bIndep hU
  obtain ⟨hXLeExp, singleInProof_50⟩ := indepInProof_35 hU
  obtain ⟨hIsUnitEqBy, coeffReverse⟩ := submoduleZModB hU
  have p1 := submoduleZModLePow (X := B'') (V := lieLeNorm X') hBuImpl
    (hBX.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' h => by simp only [lieLeNorm, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [lieLeNorm, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : mvPolynomialPolynomial_2 X₁ (fun ω => ((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)) = submoduleZMod_101 X₁ E X' := by
    funext ω
    simp only [mvPolynomialPolynomial_2, submoduleZMod_101]
    push_cast
    ring
  have p2 := submoduleZModLePow (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)) hXLeExp
    (singleInProof_50.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (submoduleInProof_35 : ℝ) * q')
    (fun ω => by
      have h := indicatorIdentityLtPow (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (submoduleInProof_35 : ℝ) * (X' ω).val ≤ (submoduleInProof_35 : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have p3Impl := submoduleZModLePow (X := submoduleZMod_114 r B'' X') (V := fun ω => -lieLeNorm (submoduleZMod_101 X₁ E X') ω) hIsUnitEqBy
    (coeffReverse.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' h => by simp only [lieLeNorm, submoduleZMod_113 ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (submoduleZMod_101 X₁ E X' ω)).le
      simp only [lieLeNorm, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hNonnegativeEqLeMaxRight : eventProbability (fun ω => lieLeNorm (submoduleZMod_101 X₁ E X') ω ≠ lieLeNorm X₁ ω + (((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)) ∨
      lieLeNorm (mvPolynomialPolynomial_2 (submoduleZMod_114 r B'' X') (fun ω => -lieLeNorm (submoduleZMod_101 X₁ E X') ω)) ω ≠
        lieLeNorm (submoduleZMod_114 r B'' X') ω + -lieLeNorm (submoduleZMod_101 X₁ E X') ω) ≤ (submoduleInProof_35 : ℝ) * q' / q + q / ((submoduleInProof_35 * M : ℕ) : ℝ) :=
    (AbsSubLeExpectEqSumDivCardTheory.addBound_5
      (B := fun ω => lieLeNorm (submoduleZMod_101 X₁ E X') ω ≠ lieLeNorm X₁ ω + (((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => lieLeNorm (mvPolynomialPolynomial_2 (submoduleZMod_114 r B'' X') (fun ω => -lieLeNorm (submoduleZMod_101 X₁ E X') ω)) ω ≠
        lieLeNorm (submoduleZMod_114 r B'' X') ω + -lieLeNorm (submoduleZMod_101 X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 p3Impl)
  refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => lieLeNorm (mvPolynomialPolynomial_2 B'' (lieLeNorm X')) ω ≠ lieLeNorm B'' ω + lieLeNorm X' ω)
    (C := fun ω => lieLeNorm (submoduleZMod_101 X₁ E X') ω ≠ lieLeNorm X₁ ω + (((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)) ∨
      lieLeNorm (mvPolynomialPolynomial_2 (submoduleZMod_114 r B'' X') (fun ω => -lieLeNorm (submoduleZMod_101 X₁ E X') ω)) ω ≠
        lieLeNorm (submoduleZMod_114 r B'' X') ω + -lieLeNorm (submoduleZMod_101 X₁ E X') ω) ?_).trans ?_
  · intro ω n1 hP2Distinct
    push_neg at n1 hP2Distinct
    obtain ⟨n2Impl, toNNRealSubmodule⟩ := hP2Distinct
    have hV : (mvPolynomialPolynomial_2 B'' (lieLeNorm X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((mvPolynomialPolynomial_2 B'' (lieLeNorm X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (submoduleZMod_101 X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + submoduleInProof_35 * (X' ω).val) := by
      have h : ((submoduleZMod_101 X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (submoduleInProof_35 : ℤ) * ((X' ω).val : ℤ)) := n2Impl
      exact_mod_cast h
    have key : mvPolynomialPolynomial_2 (submoduleZMod_114 r B'' X') (fun ω => -lieLeNorm (submoduleZMod_101 X₁ E X') ω) ω = submoduleZMod_100 r B'' X₁ E ω := by
      show (((r ω).val + submoduleInProof_35 * (mvPolynomialPolynomial_2 B'' (lieLeNorm X') ω).val : ℕ) : ZMod (submoduleInProof_35 * M)) +
          ((-(((submoduleZMod_101 X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (submoduleInProof_35 * M)) = submoduleZMod_100 r B'' X₁ E ω
      rw [hV, hX]
      simp only [submoduleZMod_100]
      push_cast
      ring
    have h3 : ((submoduleZMod_100 r B'' X₁ E ω).val : ℤ) = lieLeNorm (submoduleZMod_114 r B'' X') ω + -lieLeNorm (submoduleZMod_101 X₁ E X') ω := by
      rw [← key]
      exact toNNRealSubmodule
    intro hNeInProof
    apply hNeInProof
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 hNonnegativeEqLeMaxRight).trans ?_
    have hnn : 0 ≤ (submoduleInProof_35 : ℝ) * q' / q := by positivity
    have e2 : 2 * (submoduleInProof_35 : ℝ) * q' / q = (submoduleInProof_35 : ℝ) * q' / q + (submoduleInProof_35 : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end ArtinLSeries.MatrixDimDimData.BSubRightTheory
