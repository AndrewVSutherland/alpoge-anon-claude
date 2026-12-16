import Statements.SerreUniformityQuestion
import P.EllipticGaloisImages.WithoutComplexMultiplication.SerreUniformityQuestionLargeImageAbove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem definitionsAgree.definitions_agree :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.GaloisImages.Points ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.GaloisImages.arithmeticAction ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.GaloisImages.WithoutComplexMultiplication ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.GaloisImages.ContainsSpecialLinear ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.GaloisImages.Full :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem definitionsAgree.statement_eq_proof_type (c : ℕ) (h : _root_.GaloisImages.UniformImpl c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem definitionsAgree.cut (c : ℕ) (h : _root_.GaloisImages.UniformImpl c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem definitionsAgree.theoremProved : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := definitionsAgree.cut _ LargeGaloisImage.uniform
