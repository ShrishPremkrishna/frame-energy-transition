import FrameTransition.Main
import FrameTransition.ProjectionTheorem

open FrameTransition FrameEnergy

#check (sharpMatrixTheorem (𝕜 := ℝ) : SharpMatrixTheorem ℝ)
#check (sharpMatrixTheorem (𝕜 := ℂ) : SharpMatrixTheorem ℂ)
#check (sharpVectorTheorem (𝕜 := ℝ) : SharpVectorTheorem ℝ)
#check (sharpVectorTheorem (𝕜 := ℂ) : SharpVectorTheorem ℂ)
#check (sharpRealTheorem : SharpRealTheorem)
#check (projectionTheorem (𝕜 := ℝ) : ProjectionTheorem ℝ)
#check (projectionTheorem (𝕜 := ℂ) : ProjectionTheorem ℂ)
#print criticalExponent
#print offEnergy
#print gramMatrix
#print IsSimplexUnion
#print IsRepeatedBasis
#print IsRepeatedBasisOver
#print SharpMatrixTheorem
#print SharpVectorTheorem
#print SharpRealTheorem
#print projectionExponent
#print IsBlockProjection
#print ProjectionTheorem
#print axioms sharpMatrixTheorem
#print axioms sharpVectorTheorem
#print axioms sharpRealTheorem
#print axioms projectionTheorem
