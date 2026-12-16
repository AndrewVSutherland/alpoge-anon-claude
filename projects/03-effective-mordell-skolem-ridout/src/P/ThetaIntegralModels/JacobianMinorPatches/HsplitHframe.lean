module
public import P.ThetaIntegralModels.JacobianMinorPatches.IsReducedRankCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem mulMembership_46 [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ subalgebraInProof_24 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem algebraMapEqMul_19 [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem adjoinIdentity_31 [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    subalgebraInProof_24 R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [subalgebraInProof_24, ← Set.range_comp]
  simp only [Function.comp_def, algebraMapEqMul_19 hy]

private theorem algebraMapMembership_42 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (hvImpl : v ∈ subalgebraInProof_24 B x c) : algebraMap S K v ∈ subalgebraInProof_24 R y c := by
  rw [adjoinIdentity_31 hy]
  unfold subalgebraInProof_24 at hvImpl
  induction hvImpl using Algebra.adjoin_induction with
  | mem v hvImpl => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hvImpl)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ hvImpl hw => rw [map_add]; exact add_mem hvImpl hw
  | mul v w _ _ hvImpl hw => rw [map_mul]; exact mul_mem hvImpl hw

private theorem adjoinEqTop_32 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem algebraMapEqOne_36 [Algebra B S] [Algebra R K] [Algebra S K]
    (infinitePlaceInProof_41 : AdjoinRangeCondition_8) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (hvImpl : v ∈ subalgebraInProof_24 B x c) :
    ∃ τ ∈ subalgebraInProof_24 B x c', τ * v ∈ subalgebraInProof_24 B x c' ∧
      ∃ θ ∈ subalgebraInProof_24 R y c ⊔ subalgebraInProof_24 R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (infinitePlaceInProof_41 B S C x o hxo).2 c c' v hvImpl
  refine ⟨_, pow_mem (mulMembership_46 x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (mulMembership_46 y c' c) N), ?_⟩
  rw [map_pow, algebraMapEqMul_19 hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem hsplitHframe : ArithmeticAbelianHeightsCondition_249 := by
  intro hsplit infinitePlaceInProof_41 hderImpl hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth hrepr hSpanGtWithLp hinj hcoord hvan
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, hHfDim, hHframe_2, edgeInProof_6⟩ := hframe B S g e
  choose F hF hsmoothInProof_5 using fun a => hderImpl B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    polynomialIdentityEqAlgebraMap_2 := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    hAdjoinEqTop := adjoinEqTop_32 (B := B)
    lt := hn
    liftedAlgebraHsurj := subalgebraInProof_24 B x
    chartImpl := subalgebraInProof_24 R y
    overlap := fun c c' => subalgebraInProof_24 R y c ⊔ subalgebraInProof_24 R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    oMembership_2 := fun c => by
      simpa [hyo] using mulMembership_46 (R := R) y o c
    hPoleEqOne := by simp [hyo]
    hRedMemGrade := fun c _ hvImpl => algebraMapMembership_42 hy c hvImpl
    hChartLeOverlap := fun _ _ => le_sup_left
    hChartLeOverlap_2 := fun _ _ => le_sup_right
    exists_unit := (infinitePlaceInProof_41 B S C x o hxo).1 hadj
    hMulMembership := algebraMapEqOne_36 infinitePlaceInProof_41 hxo hy
    smooth := hsmooth
    derivationInProof_7 := D
    field := F
    hFieldEqRed := hF
    hChartMembership_2 := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v hvImpl => edgeInProof_6 _ (by rintro _ ⟨b, rfl⟩ a'; exact hrepr c b a') a v
          (Algebra.subset_adjoin hvImpl)
      rw [adjoinIdentity_31 hy] at hz ⊢
      exact hsmoothInProof_5 a _ hs z hz
    coframe := e
    expand := hHfDim
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := hSpanGtWithLp c a
      exact ⟨m, u, v, huv, hHframe_2 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n hcoord hyo hvan },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [hHfDim v, e.repr_sum_self]

end Arithmetic.AbelianHeights.PDerivationLifts
