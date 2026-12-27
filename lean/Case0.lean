import Design
namespace Sigma.Design
set_option maxHeartbeats 6000000
theorem base0 : basics 0 := by unfold basics;decide +kernel
theorem bounds0false : window 0 false := by unfold window;decide +kernel
theorem bounds0true : window 0 true := by unfold window;decide +kernel
end Sigma.Design
