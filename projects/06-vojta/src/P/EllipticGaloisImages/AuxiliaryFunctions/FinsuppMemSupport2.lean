module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMatrixZModMvPowerSeries2
public import P.EllipticGaloisImages.AuxiliaryFunctions.FiniteDimensionalSubmodule
public import P.EllipticGaloisImages.AuxiliaryFunctions.SubringEqMul
public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic2
public import P.EllipticGaloisImages.AuxiliaryFunctions.AdjugateIdentity2
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMaxLeMaxRight2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private theorem zModEqOne_4 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem zModEqDet (g : SL(2, ℤ)) (hψ : ψ.subalgebraInProof t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := by
  exact hψ.idealInProof g

private theorem zModEqOne_3 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem adjugateEqT (hψ : ψ.subalgebraInProof t) : ψ.adjugateFactorial.subalgebraInProof t := by
  exact hψ.countableLeIntermediateField

private theorem valueEqZero_225 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem dEqE_2 {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (valueEqZero_225 hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem submoduleMembership_47 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : SummableExpCondition p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine dEqE_2 hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem hasSumGtQParam_2 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem hasSumGtQParam {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, SummableExpCondition p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem mDiffGtSum {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def latticeInProof_2 : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem latticeEqFinsupp (k l : ℕ) :
    latticeInProof_2 (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [latticeInProof_2]

private noncomputable def piFinsetIcc (S : CardZModCondition p → MvPowerSeries (Fin 2) (subringInProof_6 p))
    (ψ : CardZModCondition p) (k l : ℕ) : subringInProof_6 p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem DetModularGroupCondition.zModIdentity_32 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) :
    ∃ (ratFuncEqTop : CardZModCondition p → ℕ → ℍ → ℂ) (S : CardZModCondition p → MvPowerSeries (Fin 2) (subringInProof_6 p))
      (K r : ℕ) (e : Fin r ≃ {ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1)) (n : ℕ)
      (m : CardZModCondition p → Fin r → Fin r → subringInProof_6 p) (R : CardZModCondition p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, SummableExpCondition p A (ratFuncEqTop ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            subringInProof_6 p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, ratFuncEqTop (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            iccZMod_2 c ψ m₀ N₀ then 0
          else ratFuncEqTop ψ ((k : ℤ) - (iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            iccZMod_2 c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.adjugateFactorial)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * ratFuncEqTop (e i).1.1 (e i).2 τ₁ *
          ratFuncEqTop (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => ratFuncEqTop ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => ratFuncEqTop ψ.adjugateFactorial l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
          R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨ratFuncEqTop, S, hS⟩ := H.existsMatrixZModMvPowerSeries hp ht hA
  have hMatrixZModDet_5 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k,
      SummableExpCondition p A (ratFuncEqTop ψ k) fun j => (piFinsetIcc S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have hMatrixZModDet_4 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, SummableExpCondition p A (fun τ => ratFuncEqTop ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := zModEqDet g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [CardZModCondition.mulIdentity_256, zModEqOne_3, CardZModCondition.matrixZModIdentity_9] at h
    by_cases hk : (k : ℤ) < iccZMod_2 c ψ m₀ N₀ -
        iccZMod_2 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => ratFuncEqTop ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => ratFuncEqTop ψ k (g • τ)) = ratFuncEqTop ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (iccZMod_2 c ψ m₀ N₀ -
            iccZMod_2 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have hlevel : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, ratFuncEqTop ψ k (g • τ) = ratFuncEqTop ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, CardZModCondition.matrixZModIdentity_9, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : CardZModCondition p // ψ.subalgebraInProof t} × ℕ → ℍ → ℂ := fun x => ratFuncEqTop x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    finiteDimensionalSubmodule (p := p) f A (fun x g => hMatrixZModDet_4 x.1.1 x.1.2 g x.2)
      (fun x g hg τ => hlevel x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, hIicFilter, hExistsLinearIndependentGen, hLinearIndependentEqBy⟩ := exists_linearIndependent ℂ (Set.range f)
  have hCardinalIdentity : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (hIicFilter x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype hLinearIndependentEqBy
    exact Set.finite_coe_iff.mp hli.finite
  have hQParam_2 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => hIicFilter ha
  choose idx hidx using hQParam_2
  set K : ℕ := hCardinalIdentity.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with hLogIdentity_4
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (hCardinalIdentity.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1))) ≃
      {ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => ratFuncEqTop (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : CardZModCondition p // ψ.subalgebraInProof t} × Fin (K + 1))) → ℕ → subringInProof_6 p :=
    fun i j => piFinsetIcc S (e i).1.1 (e i).2 j
  have hb : ∀ i, SummableExpCondition p A (b i) fun j => (β i j : ℂ) :=
    fun i => hMatrixZModDet_5 _ (e i).1.2 _
  have hspanImpl : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := hExistsLinearIndependentGen ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have mulLeAdd : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, (fun l => (piFinsetIcc S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => submoduleMembership_47 hb (hMatrixZModDet_5 ψ hψ k) (hspanImpl (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k l,
      piFinsetIcc S ψ k l = piFinsetIcc S ψ.adjugateFactorial l k := by
    intro ψ hψ k l
    have hAnalyticAtEqContDiffAtImplicit : ψ.adjugateFactorial.subalgebraInProof t := adjugateEqT hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (subringInProof_6 p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.adjugateFactorial)
    have hS' : HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ hAnalyticAtEqContDiffAtImplicit).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.adjugateIdentity hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := HasSumMvPowerSeriesCondition.isomorphicImpl (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold piFinsetIcc
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ l, (fun k => (piFinsetIcc S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := mulLeAdd ψ.adjugateFactorial (adjugateEqT hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := subringEqMul_2 β
    (fun x : {ψ : CardZModCondition p // ψ.subalgebraInProof t} => piFinsetIcc S x.1) (fun x k => mulLeAdd x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : CardZModCondition p → Fin _ → Fin _ → subringInProof_6 p :=
    fun ψ => if h : ψ.subalgebraInProof t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * piFinsetIcc S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have hmC : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (piFinsetIcc S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : subringInProof_6 p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : CardZModCondition p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have hn0Impl : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hMatrixZModDet_3 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = ratFuncEqTop ψ k τ := by
    intro ψ hψ k τ
    have h1 := (hasSumGtQParam_2 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (piFinsetIcc S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [hmC ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((hMatrixZModDet_5 ψ hψ k).2 τ))
  have hMatrixZModDet_2 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = ratFuncEqTop ψ.adjugateFactorial l τ := by
    intro ψ hψ l τ
    have h1 := (hasSumGtQParam hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (piFinsetIcc S ψ.adjugateFactorial l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, hmC ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((hMatrixZModDet_5 _ (adjugateEqT hψ) l).2 τ))
  have hMatrixZModDet_6 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => ratFuncEqTop ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (hasSumGtQParam hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← hMatrixZModDet_3 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have hMatrixZModDet : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => ratFuncEqTop ψ.adjugateFactorial l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (hasSumGtQParam_2 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← hMatrixZModDet_2 ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have valuationAlgebraMap_5 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ → R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (latticeInProof_2.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * ratFuncEqTop ψ k τ₂)) (fun k => by
        have h0 := ((hMatrixZModDet_5 ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, latticeEqFinsupp, piFinsetIcc, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (hMatrixZModDet_6 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have hvImpl := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [hvImpl]
    ring
  have hmdImpl : ∀ ψ : CardZModCondition p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (mDiffGtSum fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (mDiffGtSum fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨ratFuncEqTop, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, hMatrixZModDet_6 ψ hψ, hMatrixZModDet ψ hψ,
    H.existsMaxLeMaxRight hψ (hmdImpl ψ).1 (hmdImpl ψ).2 (valuationAlgebraMap_5 ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ hn0Impl _

theorem DetModularGroupCondition.finsuppMemSupport (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → subringInProof_6 p) (n : ℕ)
      (m : CardZModCondition p → Fin r → Fin r → subringInProof_6 p) (R : CardZModCondition p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, SummableExpCondition p A (b i) fun k => β i k) ∧
      (∀ (ψ : CardZModCondition p) τ₁ τ₂, ψ.subalgebraInProof t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
        R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨ratFuncEqTop, S, K, r, e, n, m, R, hn, h⟩ := H.zModIdentity_32 hF hp ht hA
  refine ⟨r, fun i => ratFuncEqTop (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end LargeGaloisImage.E
