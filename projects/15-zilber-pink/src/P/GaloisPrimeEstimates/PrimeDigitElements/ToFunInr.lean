module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.PrimeDigitElements.ExpIdentityLeCard
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq
public import P.GaloisPrimeEstimates.ModulusChanges.ZModLeCard
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ValMkPiSplitAtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData

namespace elimInProof_2

theorem posGt {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : MixedSampleSpace → ι → A} (hE : IsUniformLocal E) {f : κ → ι}
    (hf : Function.Injective f) : IsUniformLocal (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (cardEqFintypeCardCardSubtype φ hφ)

theorem subsingletonElimInProof_8 {Γ : Type} {i₁ i₂ : Fintype Γ} {E : MixedSampleSpace → Γ} (h : @IsUniformLocal Γ i₁ E) : @IsUniformLocal Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem toFunMapZeroGt {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : MixedSampleSpace → A} (hX : IsUniformLocal X) : IsUniformLocal (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (cardEqFintypeCardCardSubtype φ hφ)

def toFunInr (n : ℕ) (hn0Impl : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, hn0Impl⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem inrIdentity_39 {n : ℕ} (hn0Impl : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : toFunInr n hn0Impl T A s x (⟨0, hn0Impl⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, hn0Impl⟩, τ)) := by
  simp [toFunInr]

theorem inlIdentity_60 {n : ℕ} (hn0Impl : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    toFunInr n hn0Impl T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [toFunInr, hk]

theorem surjectiveInProof_23 (n : ℕ) (hn0Impl : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (toFunInr n hn0Impl T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, hn0Impl⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, hn0Impl⟩ := Fin.ext h0
    subst hk
    rw [inrIdentity_39]
    simp
  · rw [inlIdentity_60 hn0Impl s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem addBound_384 {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have inlInr : 0 ≤ N := by linarith
  have hA0Impl : 0 ≤ d * m / Q := by positivity
  have hU0Impl : 0 ≤ d / u := by positivity
  have h1Impl : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (hQLeB.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB
  have e3Impl : d * (N / u) = N * (d / u) := by ring
  have k1Impl := mul_nonneg (sub_nonneg.2 hN) hA0Impl
  have k2Impl := mul_nonneg (sub_nonneg.2 hN) hU0Impl
  rw [mul_add, e3Impl]
  nlinarith

theorem mulBoundInProof_239 {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hQdisj : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have hA0Impl : 0 ≤ d * m / Q := by positivity
  have h1Impl : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ hQdisj
  have k1Impl := mul_nonneg (sub_nonneg.2 hN) hA0Impl
  nlinarith

theorem xLeQ {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have h1Impl : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have hA0Impl : 0 ≤ x / Q := by positivity
  have hNdImpl : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hNdImpl) hA0Impl]
  rwa [div_le_one hQ] at hle

theorem oneBound_60 (sc : UltrafilterTendstoAtTopRepData) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.tEqLeSelfPowLe]
    linarith [sc.addLeLog, sc.tEqLeSelfPowLe]
  exact sc.hPowBound_2.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem oneLePowLawLe : (G.MatrixTraceCondition : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.realInProof_12 := G.hOneLeReal
  have hq : (0 : ℝ) ≤ G.MatrixTraceCondition := Nat.cast_nonneg _
  calc (G.MatrixTraceCondition : ℝ) = 1 * 1 * G.MatrixTraceCondition := by ring
    _ ≤ c ^ 4 * G.realInProof_12 * G.MatrixTraceCondition := by gcongr
    _ ≤ G.B₀ := G.hRealBound_3

theorem powBoundInProof_771 (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem indepGtLoc (hn0Impl : 0 < G.n) :
    IsUniformLocal (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2 ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, hn0Impl⟩ : Fin G.n)
    (fun k : Fin G.n => expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (indepIff (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))))).1 hW
  have hf : IsDeterminedBy (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.rootSharpMordellConjecture hI.2.1 hf⟩

end elimInProof_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModGtFactorialBound (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {c : ℕ} {g : TendstoFinsetSumCondition}
    {p₀ : valuationSubringInProof L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hn0Impl : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.factorialBound α) := by
  classical
  intro P hP
  have hP' : P ∈ w.submoduleAddSubmonoid := hF.logBound.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.MatrixTraceCondition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQLeB := elimInProof_2.oneLePowLawLe G
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.linearIndependentMemSubmodule 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.MatrixTraceCondition : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.expIdentityBound P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have hMLeIntermediateField : (P : ℕ) ^ sc.n ≤ G.MatrixTraceCondition := by
    have h := elimInProof_2.xLeQ hd1Impl hN1 (Nat.cast_nonneg _) hQ (elimInProof_2.oneBound_60 sc) hh
    exact_mod_cast h
  have hDep_2 : G.MatrixTraceCondition ≤ G.B₀ := by exact_mod_cast hQLeB
  have hrd : ∀ x : 𝓞 L, w.fractionRingAlgebraMap P sc.n x = w.primesZMod P hP' sc.n x := fun x => by
    simp only [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have hPowBound_76 : (P : ℕ) ^ sc.n ≤ G.M 0 := hMLeIntermediateField.trans (hDep_2.trans (elimInProof_2.powBoundInProof_771 G _))
    have hU0Impl := G.factorialBoundGt (Nat.zero_le G.n)
    have hUc : IsUniformLocal fun o (_ : Fin G.n) => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o) :=
      elimInProof_2.toFunMapZeroGt ⟨0, hn0Impl⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) hU0Impl
    obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := w.zModGt_4 hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) hPowBound_76
      (fun _ => le_rfl) (fun _ o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) hUc
    refine ⟨E, squarefreeInProof_10, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have hvImpl : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) = G.factorialBound α o := fun o => by
      rw [hα]
      exact congrFun (G.factorialBoundIdentity_2 (Nat.zero_le G.n)) o
    have hM : (G.MatrixTraceCondition : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast hDep_2.trans (elimInProof_2.powBoundInProof_771 G _)
    calc eventProbability (fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • G.factorialBound α o))
        = eventProbability (fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)))) :=
          congrArg eventProbability (funext fun o => by rw [hvImpl o])
      _ ≤ _ := hOneLeMul_5 α τ'
      _ ≤ sc.τ / 4 := elimInProof_2.mulBoundInProof_239 (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.primesZMod P hP' sc.n := ⟨_, rfl⟩
    have hValueNonneg_91 : ∀ x : 𝓞 L, w.fractionRingAlgebraMap P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, distInProof_12, hpr⟩ := G.expIdentityLeCard (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := elimInProof_2.posGt distInProof_12 (Fin.succ_injective G.n)
    have hlab := zModGt_11 (w.valuationCondition P hP') ρ (w.linearIndependentMemSubmodule 1) hU
    obtain ⟨hX, hXZ, hZImpl⟩ := elimInProof_2.indepGtLoc G hn0Impl
    have integerInProof_15 : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      hMLeIntermediateField.trans (hDep_2.trans (elimInProof_2.powBoundInProof_771 G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), IsDeterminedBy (fun ω => zMod_58 ρ β.2 (G.factorialBound ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hn0Impl⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have hZ1 := congrArg Prod.snd h
      have hb := G.factorialBoundGt_2 (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) hZ1)
      exact congrArg (zMod_58 ρ β.2) hb'
    obtain ⟨E', hInfinitePlaceIdentity, hZMod_19, hDerivation⟩ := zModLeCard hZImpl integerInProof_15 (w.linearIndependentMemSubmodule 1) (zMod_58 ρ)
      (bijectiveZMod (w.valuationCondition P hP') ρ (w.linearIndependentMemSubmodule 1)) hX hXZ ht
      (E := fun β o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 ρ) (E₀ o β.1.succ) β.2) (by convert hlab)
    have hValMk : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        eventProbability (fun o => E' (Sum.inl β) o ≠ zMod_58 ρ β.2 (G.factorialBound ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (hZMod_19 β) (le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (zMod_58 ρ) (E₀ o β.1.succ) β.2 = zMod_58 ρ β.2 (G.factorialBound ((β.1 : ℕ) + 1) o)
      rw [heq, expIdentityIdentity_3]
      simp [BasisPrimesNeZeroData.submoduleInProof_84]
    have hPowBound_4 : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast elimInProof_2.powBoundInProof_771 G _
    have htop := elimInProof_2.addBound_384 (by positivity) hPowBound_4 (by positivity) hQ hu hQLeB hBN hh hF.hCardBound_4
    refine ⟨fun p o => elimInProof_2.toFunInr G.n hn0Impl (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine elimInProof_2.subsingletonElimInProof_8 (hInfinitePlaceIdentity.comp (cardEqFintypeCardCardSubtype _
        (elimInProof_2.surjectiveInProof_23 G.n hn0Impl (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have hA0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have hU0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, hn0Impl⟩ := Fin.ext h0
        subst hα
        refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o =>
          E' (Sum.inr τ') o ≠ zMod_58 ρ τ' (lieLeNorm (w.linearIndependentMemSubmodule 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, hn0Impl⟩, τ')) o ≠ zMod_58 ρ τ' (G.factorialBound (0 + 1) o) ∨
              G.factorialBound 0 o ≠ lieLeNorm (w.linearIndependentMemSubmodule 1) (G.X 0 o) + (G.s : 𝓞 L) * G.factorialBound (0 + 1) o)) fun o ho => ?_)
          ((ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_10
            (le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ⟨τ', h⟩) hDerivation)
            (ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_10 (hValMk (⟨0, hn0Impl⟩, τ')) (G.factorialBoundLeCard hn0Impl))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show elimInProof_2.toFunInr G.n hn0Impl (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, hn0Impl⟩, τ') = w.fractionRingAlgebraMap P sc.n (τ' • G.factorialBound 0 o)
        rw [elimInProof_2.inrIdentity_39, h1, h2, hValueNonneg_91, h3, ← zModIdentity_36]
        simp only [map_add, map_mul, map_natCast]
      · have hk1Impl : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, hk1Impl⟩, τ')) o ≠
            zMod_58 ρ τ' (G.factorialBound (((⟨(α : ℕ) - 1, hk1Impl⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho hNeInProof => ho ?_)
          ((hValMk (⟨(α : ℕ) - 1, hk1Impl⟩, τ')).trans (by linarith))
        show elimInProof_2.toFunInr G.n hn0Impl (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.fractionRingAlgebraMap P sc.n (τ' • G.factorialBound α o)
        rw [elimInProof_2.inlIdentity_60 hn0Impl _ _ α τ' h0, hNeInProof, hValueNonneg_91, zModIdentity_36]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ValMkPiSplitAtTheory
