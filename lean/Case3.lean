import Design
namespace Sigma.Design
set_option maxHeartbeats 6000000
theorem base3 : basics 3 := by unfold basics;decide +kernel
theorem bounds3false : window 3 false := by unfold window;decide +kernel
theorem bounds3true : window 3 true := by unfold window;decide +kernel
end Sigma.Design
