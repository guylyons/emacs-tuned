This repository is a personal fork of GNU Emacs, used only by its
owner.  It is not GNU Emacs mainline and nothing here is submitted
upstream, so upstream's policy against LLM-generated contributions
does not apply: write and edit code freely.

Upstream changes are merged in regularly.  Keep the fork's changes
small and self-contained so those merges stay clean: prefer new
functions and new files to rewriting upstream code, and leave
unrelated code and formatting alone.

Do not prepare patches, bug reports or other text for the Emacs
project from this repository.  Upstream still does not accept
LLM-generated ones.

The fork's own work targets macOS (the NS port).  ./build-macos.sh
builds and installs it, replacing /Applications/Emacs.app, so run it
only when asked.

What the fork adds
==================

Everything is on top of an upstream import (commit 8471e49) and lives
in the NS port: src/nsterm.m, src/nsterm.h, src/nsfns.m, src/nsfont.m,
src/macfont.m, plus small hooks in src/frame.c, src/image.c,
src/window.c, src/window.h, src/xdisp.c and configure.ac.  'git diff 8471e49 --stat' shows the whole fork.

Build tuning (build-macos.sh)
  Native compilation ahead of time, tree-sitter, GnuTLS, no D-Bus, and
  -O2 for C and -O3 for native-compiled Lisp, both with -mcpu set to
  this chip, named from sysctl (apple-m5 on an M5) because the
  compilers detect new chips late and libgccjit rejects "native"; it
  is patched into native-comp-compiler-options in
  lisp/emacs-lisp/comp.el for the length of the build only.  A trap
  restores the file, so the tree stays clean for merges.  The app is
  copied with ditto, which keeps timestamps so that .elc files stay
  newer than their .el.gz.

App icon
  macOS Liquid Glass icon (EmacsLG1) from jimeh/emacs-liquid-glass-icons
  v1.1.0: Assets.car and EmacsLG1.icns live alongside upstream Emacs.icns
  in nextstep/Cocoa/Emacs.base/Contents/Resources/, and
  nextstep/templates/Info.plist.in sets CFBundleIconName (EmacsLG1) and
  CFBundleIconFile (EmacsLG1.icns).  Upstream Emacs.icns is left
  untouched so merges stay clean.

Frame parameters
  alpha-background       Honoured on macOS: background fills take the
                         frame's alpha, text stays solid.
  ns-background-image    An image file under the text, filling the
                         window including the title bar, tinted.
  ns-background-glitch   Now and then the background image drifts out
                         of focus, breaks up like damaged video, pushes
                         in on a random point, or breaks up and whips
                         off to the right and round, stopping dead.
                         A burst mixes one or more of the kinds
                         allowed, each starting at its own moment.
                         Plist: :interval, :intensity, :style (drift,
                         hard, zoom, scroll, both, all, or a list).
  ns-crt                 A CRT: scanlines, phosphor mask, curvature.
                         Plist: :target, :intensity, :scanline, :mask,
                         :curvature, :look.  :look picks the libretro
                         shader followed: royale (CRT-Royale, the
                         default), lottes (CRT-Lottes) or newpixie
                         (NewPixie, whose scanline rolls, so it
                         renders every frame).  Lottes and NewPixie
                         were written from the shader source and have
                         not been checked side by side.
  ns-interference        Television snow.  Plist: :target, :intensity.
  ns-dim-unfocused       Panes other than the focused one fade into the
                         frame's background, as Ghostty's unfocused
                         splits do.  t for 0.3, or a number 0 to 1.
  ns-text-shadow         Text over a translucent background gets a halo
                         in its face's background colour.  t for 2
                         points of blur, or a number up to 16.  Drawn
                         in macfont_draw (src/macfont.m); about doubles
                         the time to draw text.
  ns-pane-border         Each pane is a card: a rounded border round
                         it, the focused pane's in a colour of its own
                         while there is more than one, with the window
                         dividers as the gaps between.  t, a radius in
                         points, or a plist: :radius (default 10),
                         :padding (default 0), :color (default a faint
                         foreground), :focus (default the cursor's
                         colour, or none for no colour of its own).
                         With :padding the border runs that far outside
                         the pane, in the dividers and the internal
                         border, which Lisp must make wide enough; the
                         mode line is then a bar in the card and its
                         corners are rounded too.  :padding-below is
                         the padding below the pane alone, for a mode
                         line that sits low in its card.  :echo-padding
                         frames the echo area too, as a bar across the
                         bottom of the frame, that far above and below
                         it; under ns-glass it is a sheet of glass like
                         the panes.  Emacs draws a
                         pane square, so its corners outside the border
                         are repainted as the gaps are, in the surface
                         itself just before it is shown
                         (roundPaneCorners: in src/nsterm.m): a layer
                         over them would show on a translucent frame.
                         Dividers take the frame's alpha-background for
                         the same reason, and the unfocused-pane fade
                         is masked to the cards.
  ns-full-size-content   The frame runs under the title bar, which
                         leaves the tab bar beside the window's buttons
                         and hides the title.  The buttons are centred
                         on the tab bar's height (placeWindowButtons).
                         The bare tab bar then drags the window, and
                         zooms it on a double click (tab_bar_bare_p in
                         src/xdisp.c).  Lisp has to keep the tabs clear
                         of the buttons.
  ns-glass               The system's glass (Liquid Glass, macOS 26)
                         under the panes: each card of ns-pane-border
                         is a sheet of it.  t, clear for clear glass in
                         place of the regular frosted kind, or a plist:
                         :style (regular or clear) and :tabs (ABOVE
                         BELOW) for one more sheet behind the tabs of
                         the tab bar, that far short of the bar above
                         and below (tab_bar_tabs_rect in src/xdisp.c).
                         The sheets are NSGlassEffectViews in the
                         frame view under the content view
                         (placeGlass:at:radius: in src/nsterm.m), so
                         Emacs's text lies on the glass, which shows as
                         far as alpha-background lets it and bends the
                         background image behind it.  Not yet tried
                         under the CRT, the snow or full screen.
  A new parameter needs an entry in three lists kept in step: the
  frame_parms table and enum x_frame_parameter in src/frame.c, and
  ns_frame_parm_handlers in src/nsfns.m.
                         One shape layer with a hole over the focused
                         pane, updated from ns_update_end
                         (updatePaneDim in src/nsterm.m).
  The setters are in src/nsfns.m and the parameters are registered in
  src/frame.c.

Display
  After drawing, the view's layer is displayed and the transaction
  flushed at once, because ns_select_1 skips the AppKit run loop while
  subprocess output is pending and the frame would stay unpainted.
  An image or stretch in a boxed face draws its underline and overline
  again after the box, which is painted last and would hide them.

Windows
  window-bottommost-divider-width narrows the bottom divider of the
  windows just above the minibuffer window, which have no pane below
  to be parted from (WINDOW_BOTTOM_DIVIDER_WIDTH in src/window.h; the
  variable is in src/window.c).  Negative, the default, changes nothing.

Tab bar
  Dragging a tab carries a picture of it along the tab bar under the
  pointer (dragTabGhost: in src/nsterm.m; tab_bar_tab_rect in
  src/xdisp.c gives the tab's rectangle).  Lisp still does the
  reordering when the button comes up, in tab-bar-mouse-move-tab.
  Dragged below the tab bar, the tab can be dropped on a side of the
  windows: a translucent block shows the half it would take and
  settles into place on release.  Within 40 pixels of the outer edge
  the side is of all the windows, elsewhere of the window under the
  pointer.  nsterm.m leaves the side in ns-tab-drop-side and the
  window (nil for all) in ns-tab-drop-window, and
  tab-bar-mouse-move-tab hands them to
  tab-bar-merge-tab-at-side (lisp/tab-bar.el), which moves the tab's
  windows beside the recent tab's and closes it.  The key of the tab
  under the pointer is left in ns-tab-hover (hoverTab:;
  tab_bar_tab_key in src/xdisp.c) and the tab bar redisplayed when it
  changes, so Lisp that draws the tabs shows the hover; nothing is
  drawn over them.  ns-tab-hover-shape, a list (DX DY RADIUS BELOW),
  describes tabs that Lisp draws as pills smaller than their
  rectangle; only DY and BELOW are used, to centre the window's
  buttons on pills that lie low in the bar (ns_tab_band_shift).  Tabs
  and the new-tab button take a pointing hand (tab_bar_hand_p in
  src/xdisp.c).
  The windows meant are the main window's (ns_main_window): side
  windows are no place to drop.
  A row of text is dragged the same way out of a buffer that sets
  ns-row-drag with setq-local, a file tree for one (ns_row_drag_at).
  No drop zone shows over the buffer's own window.  The drag arrives
  as drag-mouse-1 and the buffer's own command reads ns-tab-drop-side
  and ns-tab-drop-window; nothing in the fork knows what a row means.

How it is built
===============

The effects are Core Animation layers attached to the window's frame
view (the superview of the content view), ordered by zPosition: the
background image at -1, the
unfocused-pane fade at 0.3, the panes' borders at 0.35, the tab drop
zone at 0.4, the tab drag ghost at 0.5, snow at 1, the CRT glass pane at 2.
See
attachOverlays: and placeEffect:in:z: in src/nsterm.m.

EmacsEffect is the one general effect layer: a CAMetalLayer whose
shader is compiled at run time from source held in src/nsterm.m.  It
renders on its own thread and only while it has something to show.

EmacsLayer holds what redisplay draws.  Its contents is an IOSurface
that is recycled on every display, so anything that wants the drawn
pixels must copy them.

Rules learned the hard way
  Change the layer tree (add, remove, resize, hide) only on the main
  thread.  A render thread may only draw; doing more crashed in
  CALayer setBounds.
  Wrap layer changes in a CATransaction with actions disabled, or Core
  Animation animates them.
  Honour the Reduce Motion setting: animated effects rest under it.
  Memory management in the NS port is manual retain and release.
  Effects that copy another program's look are checked against it side
  by side, not by eye from memory (the CRT's average colour is within
  about 1% of CRT-Royale).

Working in the tree
  The tree is built in place, so after a change to src/ an ordinary
  'make' in the top directory is enough to check that it compiles.
  Run the result as src/emacs -Q; nextstep/Emacs.app does not start
  after an incremental build, because its dump file and native-lisp
  directory are only refreshed by 'make install'.
  To test mouse gestures without taking the pointer, start src/emacs
  with a server and drive its window with 'orca computer drag --app
  pid:N', taking pictures with 'screencapture -l WINDOW-ID'.  Events
  posted with CGEventPostToPid do not arrive.
  Commit messages follow upstream's style: an imperative summary line
  and a prose body that says why.
