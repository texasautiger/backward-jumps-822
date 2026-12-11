import ScalarContinuation
import FiniteDimensionalContinuation
import InfiniteDimensionalCounterexample

#print axioms TimeScale.Nonlinear.scalar_predecessor_mem_ball
#print axioms TimeScale.Nonlinear.IsMaximalSolution.backward_window_real
#print axioms TimeScale.Nonlinear.IsMaximalSolution.window_real
#check @TimeScale.Nonlinear.IsMaximalSolution.window_real
#print axioms brouwer_fixed_point
#print axioms TimeScale.Nonlinear.finiteDimensional_predecessor_mem_ball
#print axioms TimeScale.Nonlinear.IsMaximalSolution.backward_window_finiteDimensional
#print axioms TimeScale.Nonlinear.IsMaximalSolution.window_finiteDimensional
#check @TimeScale.Nonlinear.IsMaximalSolution.window_finiteDimensional
open SequenceJump
#synth CompleteSpace E
#synth TopologicalSpace.SeparableSpace E
#print axioms infinite_dimensional
#print axioms jump_bijective
#print axioms unique_predecessor
#print axioms predecessor_norm
#print axioms velocity_lip
#print axioms rd
#print axioms regressive
#print axioms localLip
#print axioms localBound
#print axioms window_bound
#print axioms backward_jump_fails
#print axioms maximal_counterexample
#check maximal_counterexample

