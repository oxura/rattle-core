// SPDX-License-Identifier: Apache-2.0
// SDL owns the display and its event union. The RGB buffer belongs to Rattle.
#include <SDL3/SDL.h>
#include <stdio.h>

SDL_Window *desk_open(int width, int height) {
    if (!SDL_Init(SDL_INIT_VIDEO)) return NULL;
    SDL_Window *window = SDL_CreateWindow("Rattle Warehouse", width, height, SDL_WINDOW_RESIZABLE);
    if (!window) return NULL;
    if (!SDL_SetWindowMinimumSize(window, 320, 440) || !SDL_StartTextInput(window)) {
        SDL_DestroyWindow(window);
        return NULL;
    }
    return window;
}

void desk_close(SDL_Window *window, bool failed) {
    if (failed) fprintf(stderr, "SDL: %s\n", SDL_GetError());
    if (window) {
        SDL_StopTextInput(window);
        SDL_DestroyWindow(window);
    }
    SDL_Quit();
}

bool desk_present(SDL_Window *window, const uint8_t *rgb, size_t length, int w, int h) {
    if (w <= 0 || h <= 0 || w > 16384 || h > 16384 || length != (size_t)w * h * 3)
        return SDL_SetError("Invalid RGB frame");
    SDL_Surface *target = SDL_GetWindowSurface(window);
    if (!target) return false;
    SDL_Surface *frame = SDL_CreateSurfaceFrom(w, h, SDL_PIXELFORMAT_RGB24, (void *)rgb, w * 3);
    if (!frame) return false;
    bool ok = SDL_BlitSurfaceScaled(frame, NULL, target, NULL, SDL_SCALEMODE_NEAREST);
    SDL_DestroySurface(frame);
    return ok && SDL_UpdateWindowSurface(window);
}

// ASCII for text and controls; other events match the tags in desktop.rt.
int desk_wait(SDL_Window *window, float *x, float *y, float *scroll) {
    SDL_Event e;
    while (SDL_WaitEvent(&e)) {
        switch (e.type) {
        case SDL_EVENT_QUIT:
        case SDL_EVENT_WINDOW_CLOSE_REQUESTED: return 0;
        case SDL_EVENT_WINDOW_EXPOSED:
        case SDL_EVENT_WINDOW_RESIZED: {
            int w, h;
            if (!SDL_GetWindowSize(window, &w, &h)) return -1;
            if (w <= 0 || h <= 0) break;
            *x = w;
            *y = h;
            return -2;
        }
        case SDL_EVENT_MOUSE_MOTION:
            *x = e.motion.x;
            *y = e.motion.y;
            return -3;
        case SDL_EVENT_MOUSE_BUTTON_DOWN:
            if (e.button.button != SDL_BUTTON_LEFT) break;
            *x = e.button.x;
            *y = e.button.y;
            return -4;
        case SDL_EVENT_MOUSE_WHEEL:
            *x = e.wheel.mouse_x;
            *y = e.wheel.mouse_y;
            *scroll = e.wheel.y * (e.wheel.direction == SDL_MOUSEWHEEL_FLIPPED ? 40 : -40);
            return -5;
        case SDL_EVENT_WINDOW_MOUSE_LEAVE: return -6;
        case SDL_EVENT_TEXT_INPUT: {
            const unsigned char *s = (const unsigned char *)e.text.text;
            // The RPUI atlas is ASCII only. Never accept a prefix of a composite input.
            return s[0] >= 32 && s[0] < 127 && !s[1] ? s[0] : '?';
        }
        case SDL_EVENT_KEY_DOWN:
            if ((e.key.mod & SDL_KMOD_CTRL) && e.key.key == SDLK_Q) return 0;
            switch (e.key.key) {
            case SDLK_TAB: return e.key.mod & SDL_KMOD_SHIFT ? -7 : '\t';
            case SDLK_LEFT: return -8;
            case SDLK_RIGHT: return -9;
            case SDLK_HOME: return -10;
            case SDLK_END: return -11;
            case SDLK_KP_ENTER:
            case SDLK_RETURN: if (!e.key.repeat) return '\r'; break;
            case SDLK_ESCAPE: case SDLK_BACKSPACE: case SDLK_DELETE: return (int)e.key.key;
            }
            break;
        }
    }
    return -1;
}
